package mergecheck

import "strconv"

// SubsetWitness 下界证明的一项:子集 Subset 移除后仍存在违规 Witness。
type SubsetWitness struct {
	Subset  []int
	Witness Violation
}

// Certificate 最优性证书,可由第三方仅凭实例独立验证(见 Verify):
//   - Removed:最少移除/拆开的标签集合(上界,移除后无违规);
//   - Relevant:全部相关标签(出现在任一混合来源序列中的标签);
//   - Lower:对 Relevant 的每个 (|Removed|-1) 子集,各附一个移除后仍然
//     成立的违规见证(下界,证明任何更小的移除集合都不够)。
//
// 下界只需覆盖相关标签:若全集上存在更小的可行移除集 W,则 W 交相关集
// 也可行(不相关标签不出现在任何冲突组中,删去它们不会放走任何冲突),
// 故相关集内无 (k-1) 可行子集即全局面内无 (k-1) 可行子集。
type Certificate struct {
	Removed  []int
	Relevant []int
	Lower    []SubsetWitness
}

func combinations(s []int, k int) [][]int {
	var out [][]int
	var cur []int
	var rec func(start int)
	rec = func(start int) {
		if len(cur) == k {
			out = append(out, append([]int(nil), cur...))
			return
		}
		for i := start; i <= len(s)-(k-len(cur)); i++ {
			cur = append(cur, s[i])
			rec(i + 1)
			cur = cur[:len(cur)-1]
		}
	}
	if k == 0 {
		return [][]int{{}}
	}
	rec(0)
	return out
}

func removedSet(s []int) map[int]bool {
	m := make(map[int]bool, len(s))
	for _, x := range s {
		m[x] = true
	}
	return m
}

// MinRepair 在相关标签上按基数 0,1,2,... 穷举,返回首个可行移除集合的
// 最优性证书。单调性(移除更多标签不会产生新冲突)保证首个可行即最小。
func (in *Instance) MinRepair() *Certificate {
	rel := in.RelevantLabels()
	cert := &Certificate{Relevant: rel}
	if in.FindViolation(nil, nil) == nil {
		return cert // 本来就无违规,移除空集
	}
	for k := 1; k <= len(rel); k++ {
		for _, s := range combinations(rel, k) {
			if in.FindViolation(removedSet(s), nil) == nil {
				cert.Removed = s
				for _, t := range combinations(rel, k-1) {
					w := in.FindViolation(removedSet(t), nil)
					if w == nil {
						panic("mergecheck: 单调性被破坏")
					}
					cert.Lower = append(cert.Lower, SubsetWitness{Subset: t, Witness: *w})
				}
				return cert
			}
		}
	}
	panic("mergecheck: 不可达(移除全部相关标签必然可行)")
}

// CheckWitness 独立验证一个违规见证:赋值被允许、A/B 未被移除、
// 来源不同,且在指定视图中被归并进同一可观察序列。
func (in *Instance) CheckWitness(subset []int, w *Violation) bool {
	if w.View < 0 || w.View > 2 {
		return false
	}
	if w.A < 0 || w.A >= len(in.Labels) || w.B < 0 || w.B >= len(in.Labels) {
		return false
	}
	removed := removedSet(subset)
	if removed[w.A] || removed[w.B] {
		return false
	}
	if len(w.Assignment) != len(in.VarNames) || !in.allowed(w.Assignment) {
		return false
	}
	for i, v := range w.Assignment {
		if v < 0 || v >= in.Domain[i] {
			return false
		}
	}
	if in.Labels[w.A].Source == in.Labels[w.B].Source {
		return false
	}
	u := in.unionView(w.View, w.Assignment, removed, nil)
	return u.find(w.A, nil) == u.find(w.B, nil)
}

func subsetKey(s []int) string {
	key := ""
	for _, x := range s {
		key += strconv.Itoa(x) + ","
	}
	return key
}

func sortedCopy(s []int) []int {
	out := append([]int(nil), s...)
	for i := 1; i < len(out); i++ {
		for j := i; j > 0 && out[j] < out[j-1]; j-- {
			out[j], out[j-1] = out[j-1], out[j]
		}
	}
	return out
}

// Verify 独立验证最优性证书,不依赖 MinRepair 的搜索过程:
//  1. 重新计算相关标签集并与证书记录比对;
//  2. 重算确认移除 Removed 后无违规(上界);
//  3. 确认 Lower 恰好覆盖 Relevant 的每个 (k-1) 子集且每个见证有效(下界)。
func (in *Instance) Verify(cert *Certificate) bool {
	rel := in.RelevantLabels()
	if subsetKey(rel) != subsetKey(sortedCopy(cert.Relevant)) {
		return false
	}
	if in.FindViolation(removedSet(cert.Removed), nil) != nil {
		return false
	}
	k := len(cert.Removed)
	if k == 0 {
		return len(cert.Lower) == 0
	}
	want := combinations(rel, k-1)
	if len(cert.Lower) != len(want) {
		return false
	}
	seen := map[string]bool{}
	relSet := removedSet(rel)
	for _, sw := range cert.Lower {
		if len(sw.Subset) != k-1 {
			return false
		}
		for _, x := range sw.Subset {
			if !relSet[x] {
				return false
			}
		}
		key := subsetKey(sortedCopy(sw.Subset))
		if seen[key] {
			return false
		}
		seen[key] = true
		if !in.CheckWitness(sw.Subset, &sw.Witness) {
			return false
		}
	}
	return len(seen) == len(want)
}
