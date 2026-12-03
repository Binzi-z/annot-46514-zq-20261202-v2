// Package mergecheck 离线防护演练:检查不同来源的合成状态标签是否可能在
// 三个上报端视图中被归并成同一个可观察序列,并给出最少移除/拆开集合与
// 可独立验证的最优性证书。
//
// 形式化模型:
//   - 标签身份 = (名字, 代, 来源)。不同代复用同名是不同标签。
//   - 校准变量取有限域值;全局约束(CNF 子句)在所有三个视图中共享同一次赋值。
//   - 每个视图发布若干归并范围,范围带守卫(校准字面量合取);赋值满足守卫时
//     范围生效,范围内未移除的标签并入同一可观察序列。
//   - 违规:存在被允许的全局赋值与某个视图,使不同来源的标签连通。
//   - 修复:移除一个标签即把它从所有归并范围中拆开;求最少移除集合。
package mergecheck

// Label 合成状态标签。Name 可跨代复用,身份包含 Gen。
type Label struct {
	Name   string
	Gen    int
	Source string
}

// Literal 校准字面量:变量 Var(下标)取值 Val。
type Literal struct {
	Var int
	Val int
}

// Guard 字面量合取:全部满足时归并范围生效。
type Guard []Literal

// MergeRange 一个已公布的归并范围(Labels 为 Instance.Labels 下标)。
type MergeRange struct {
	Labels []int
	Guard  Guard
}

// Clause 字面量析取:至少一个成立(全局校准约束,CNF)。
type Clause []Literal

// Instance 一次演练快照。
type Instance struct {
	VarNames []string
	Domain   []int // 每个校准变量的域大小,取值 0..Domain[i]-1
	Clauses  []Clause
	Labels   []Label
	Views    [3][]MergeRange
	Version  [3]uint64 // 每次处置变更递增,供增量复查
}

// SetViewRanges 处置变更:替换某视图已公布的归并范围并递增版本。
func (in *Instance) SetViewRanges(v int, rs []MergeRange) {
	in.Views[v] = rs
	in.Version[v]++
}

// Stats 计数器:Comparisons 记录检查过程中实际执行的比较次数
// (守卫字面量比较、并查集父指针/秩比较、组内来源比较)。
type Stats struct{ Comparisons int }

func (st *Stats) cmp() {
	if st != nil {
		st.Comparisons++
	}
}

// allowed 赋值是否满足全部全局校准约束。
func (in *Instance) allowed(a []int) bool {
	for _, c := range in.Clauses {
		ok := false
		for _, lit := range c {
			if a[lit.Var] == lit.Val {
				ok = true
				break
			}
		}
		if !ok {
			return false
		}
	}
	return true
}

// Assignments 枚举所有被允许的全局校准赋值(小实例独立穷举)。
func (in *Instance) Assignments() [][]int {
	var out [][]int
	cur := make([]int, len(in.VarNames))
	var rec func(i int)
	rec = func(i int) {
		if i == len(cur) {
			if in.allowed(cur) {
				out = append(out, append([]int(nil), cur...))
			}
			return
		}
		for v := 0; v < in.Domain[i]; v++ {
			cur[i] = v
			rec(i + 1)
		}
	}
	rec(0)
	return out
}

func (in *Instance) guardMatches(g Guard, a []int, st *Stats) bool {
	for _, lit := range g {
		st.cmp()
		if a[lit.Var] != lit.Val {
			return false
		}
	}
	return true
}

type uf struct {
	parent []int
	rank   []int
}

func newUF(n int) *uf {
	p := make([]int, n)
	for i := range p {
		p[i] = i
	}
	return &uf{parent: p, rank: make([]int, n)}
}

func (u *uf) find(x int, st *Stats) int {
	for {
		st.cmp()
		if u.parent[x] == x {
			return x
		}
		u.parent[x] = u.parent[u.parent[x]]
		x = u.parent[x]
	}
}

func (u *uf) union(a, b int, st *Stats) {
	ra, rb := u.find(a, st), u.find(b, st)
	st.cmp()
	if ra == rb {
		return
	}
	st.cmp()
	if u.rank[ra] < u.rank[rb] {
		ra, rb = rb, ra
	}
	u.parent[rb] = ra
	if u.rank[ra] == u.rank[rb] {
		u.rank[ra]++
	}
}

// unionView 在赋值 a 下对视图 v 的生效范围做并查集归并(跳过已移除标签)。
func (in *Instance) unionView(v int, a []int, removed map[int]bool, st *Stats) *uf {
	u := newUF(len(in.Labels))
	for _, r := range in.Views[v] {
		if !in.guardMatches(r.Guard, a, st) {
			continue
		}
		first := -1
		for _, lb := range r.Labels {
			if removed[lb] {
				continue
			}
			if first < 0 {
				first = lb
			} else {
				u.union(first, lb, st)
			}
		}
	}
	return u
}

// Violation 违规见证:赋值 Assignment 下,视图 View 中不同来源的
// 标签 A、B 被归并进同一个可观察序列。
type Violation struct {
	Assignment []int
	View       int
	A, B       int
}

// viewConflict 检查单视图单赋值,返回首个违规见证或 nil。
func (in *Instance) viewConflict(v int, a []int, removed map[int]bool, st *Stats) *Violation {
	u := in.unionView(v, a, removed, st)
	groups := map[int][]int{}
	for i := range in.Labels {
		if removed[i] {
			continue
		}
		r := u.find(i, st)
		groups[r] = append(groups[r], i)
	}
	for _, g := range groups {
		if len(g) < 2 {
			continue
		}
		s0 := in.Labels[g[0]].Source
		for _, lb := range g[1:] {
			st.cmp()
			if in.Labels[lb].Source != s0 {
				return &Violation{Assignment: append([]int(nil), a...), View: v, A: g[0], B: lb}
			}
		}
	}
	return nil
}

// FindViolation 穷举所有被允许的全局赋值与三个视图,返回首个违规见证。
// removed 为nil时表示不移除任何标签。
func (in *Instance) FindViolation(removed map[int]bool, st *Stats) *Violation {
	for _, a := range in.Assignments() {
		for v := 0; v < 3; v++ {
			if w := in.viewConflict(v, a, removed, st); w != nil {
				return w
			}
		}
	}
	return nil
}

// RelevantLabels 出现在任一混合来源可观察序列中的标签。
// 移除集合只需在相关标签中寻找:移除后任何冲突组都是原冲突组的子集,
// 故不相关标签永远不会参与冲突,移除它不能减少冲突。
func (in *Instance) RelevantLabels() []int {
	seen := map[int]bool{}
	for _, a := range in.Assignments() {
		for v := 0; v < 3; v++ {
			u := in.unionView(v, a, nil, nil)
			groups := map[int][]int{}
			for i := range in.Labels {
				r := u.find(i, nil)
				groups[r] = append(groups[r], i)
			}
			for _, g := range groups {
				mixed := false
				for _, lb := range g[1:] {
					if in.Labels[lb].Source != in.Labels[g[0]].Source {
						mixed = true
						break
					}
				}
				if mixed {
					for _, lb := range g {
						seen[lb] = true
					}
				}
			}
		}
	}
	out := make([]int, 0, len(seen))
	for lb := range seen {
		out = append(out, lb)
	}
	// 排序保证结果确定性。
	for i := 1; i < len(out); i++ {
		for j := i; j > 0 && out[j] < out[j-1]; j-- {
			out[j], out[j-1] = out[j-1], out[j]
		}
	}
	return out
}

// Checker 增量复查器:缓存每个(视图, 赋值)的冲突结论,
// 处置变更只重算版本变化的视图。假定变更不改全局校准约束。
type Checker struct {
	In       *Instance
	Stats    Stats
	assigns  [][]int
	conflict [3][]bool
	computed [3]uint64
}

// NewChecker 构造增量复查器(首次 AnyViolation 为全量计算)。
func NewChecker(in *Instance) *Checker {
	c := &Checker{In: in, assigns: in.Assignments()}
	for v := 0; v < 3; v++ {
		c.conflict[v] = make([]bool, len(c.assigns))
		c.computed[v] = ^uint64(0) // 强制首次全量计算
	}
	return c
}

// AnyViolation 是否存在违规;只重算自上次以来变更过的视图。
func (c *Checker) AnyViolation() bool {
	for v := 0; v < 3; v++ {
		if c.computed[v] != c.In.Version[v] {
			for ai, a := range c.assigns {
				c.conflict[v][ai] = c.In.viewConflict(v, a, nil, &c.Stats) != nil
			}
			c.computed[v] = c.In.Version[v]
		}
	}
	for v := 0; v < 3; v++ {
		for _, b := range c.conflict[v] {
			if b {
				return true
			}
		}
	}
	return false
}
