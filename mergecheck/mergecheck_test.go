package mergecheck

import (
	"math/rand"
	"testing"
)

// 基本判定:不同来源被归并即违规;同来源不违规。
func TestBasicCrossSourceViolation(t *testing.T) {
	in := &Instance{
		VarNames: []string{"x"},
		Domain:   []int{2},
		Labels: []Label{
			{Name: "a", Gen: 1, Source: "S1"},
			{Name: "b", Gen: 1, Source: "S2"},
		},
		Views: [3][]MergeRange{{{Labels: []int{0, 1}}}, nil, nil},
	}
	w := in.FindViolation(nil, nil)
	if w == nil || w.View != 0 {
		t.Fatalf("expected violation in view 0, got %+v", w)
	}
	in.Labels[1].Source = "S1"
	if w := in.FindViolation(nil, nil); w != nil {
		t.Fatalf("same-source merge must not violate, got %+v", w)
	}
}

// 共享校准变量跨视图取同值:一次全局赋值同时决定所有视图的生效范围。
func TestSharedCalibrationAcrossViews(t *testing.T) {
	in := &Instance{
		VarNames: []string{"x"},
		Domain:   []int{3},
		Labels: []Label{
			{Name: "a", Gen: 1, Source: "S1"},
			{Name: "b", Gen: 1, Source: "S2"},
			{Name: "c", Gen: 1, Source: "S1"},
			{Name: "d", Gen: 1, Source: "S3"},
		},
		Views: [3][]MergeRange{
			{{Labels: []int{0, 1}, Guard: Guard{{Var: 0, Val: 1}}}},
			{{Labels: []int{2, 3}, Guard: Guard{{Var: 0, Val: 2}}}},
			nil,
		},
	}
	// 约束 x=2:视图0的冲突被抑制,只有视图1在 x=2 下冲突。
	in.Clauses = []Clause{{{Var: 0, Val: 2}}}
	w := in.FindViolation(nil, nil)
	if w == nil || w.View != 1 || w.Assignment[0] != 2 {
		t.Fatalf("expected view-1 violation at x=2, got %+v", w)
	}
	// 约束 x=0:两个守卫都不生效,无违规。
	in.Clauses = []Clause{{{Var: 0, Val: 0}}}
	if w := in.FindViolation(nil, nil); w != nil {
		t.Fatalf("guards inactive under x=0, got %+v", w)
	}
}

// 局部视图均冲突但联立无解:每个视图各自在某种赋值下有跨来源归并,
// 但全局校准约束联立不可满足,因而不存在任何可观察的违规。
func TestLocalConflictJointUnsat(t *testing.T) {
	in := &Instance{
		VarNames: []string{"x"},
		Domain:   []int{3},
		Labels: []Label{
			{Name: "a", Gen: 1, Source: "S1"}, {Name: "b", Gen: 1, Source: "S2"},
			{Name: "c", Gen: 1, Source: "S1"}, {Name: "d", Gen: 1, Source: "S2"},
			{Name: "e", Gen: 1, Source: "S1"}, {Name: "f", Gen: 1, Source: "S2"},
		},
		Views: [3][]MergeRange{
			{{Labels: []int{0, 1}, Guard: Guard{{Var: 0, Val: 0}}}},
			{{Labels: []int{2, 3}, Guard: Guard{{Var: 0, Val: 1}}}},
			{{Labels: []int{4, 5}, Guard: Guard{{Var: 0, Val: 2}}}},
		},
	}
	// 局部:去掉全局约束,三个视图各自都冲突。
	for v := 0; v < 3; v++ {
		if w := in.viewConflict(v, []int{v}, nil, nil); w == nil {
			t.Fatalf("view %d should conflict locally", v)
		}
	}
	if in.FindViolation(nil, nil) == nil {
		t.Fatal("without constraints a violation must exist")
	}
	// 联立无解:x∈{0,1} 且 x=2,没有任何被允许的赋值。
	in.Clauses = []Clause{
		{{Var: 0, Val: 0}, {Var: 0, Val: 1}},
		{{Var: 0, Val: 2}},
	}
	if n := len(in.Assignments()); n != 0 {
		t.Fatalf("constraints must be jointly unsat, got %d assignments", n)
	}
	if w := in.FindViolation(nil, nil); w != nil {
		t.Fatalf("jointly unsat constraints must yield no violation, got %+v", w)
	}
	cert := in.MinRepair()
	if len(cert.Removed) != 0 || !in.Verify(cert) {
		t.Fatalf("empty removal expected with valid certificate, got %+v", cert)
	}
}

// 不同代标签复用:同名不同代是不同标签;跨代同名归并属跨来源冲突。
func TestGenerationReuse(t *testing.T) {
	in := &Instance{
		VarNames: []string{"x"},
		Domain:   []int{2},
		Labels: []Label{
			{Name: "L7", Gen: 1, Source: "SA"},
			{Name: "L7", Gen: 2, Source: "SB"}, // 同名复用,不同代不同来源
			{Name: "L8", Gen: 1, Source: "SA"},
		},
		Views: [3][]MergeRange{
			{{Labels: []int{0, 2}}}, // 同代同源:合法
			{{Labels: []int{0, 1}}}, // 跨代同名:非法
			nil,
		},
	}
	w := in.FindViolation(nil, nil)
	if w != nil && w.View == 0 {
		t.Fatalf("same-source same-gen merge must be legal, got %+v", w)
	}
	if w == nil || w.View != 1 {
		t.Fatalf("cross-generation reuse of L7 must violate in view 1, got %+v", w)
	}
	// 拆掉跨代复用标签 L7@gen2 后无违规。
	if w := in.FindViolation(map[int]bool{1: true}, nil); w != nil {
		t.Fatalf("removing reused label must repair, got %+v", w)
	}
}

// 最少移除与证书:两个互不相交的冲突,答案为 2;篡改证书必须验失败。
func TestMinRepairAndCertificate(t *testing.T) {
	in := &Instance{
		VarNames: []string{"x"},
		Domain:   []int{2},
		Labels: []Label{
			{Name: "a", Gen: 1, Source: "S1"}, {Name: "b", Gen: 1, Source: "S2"},
			{Name: "c", Gen: 1, Source: "S1"}, {Name: "d", Gen: 1, Source: "S2"},
			{Name: "e", Gen: 1, Source: "S1"},
		},
		Views: [3][]MergeRange{
			{{Labels: []int{0, 1}}, {Labels: []int{2, 3}}, {Labels: []int{4}}},
			nil, nil,
		},
	}
	cert := in.MinRepair()
	if len(cert.Removed) != 2 {
		t.Fatalf("expected 2 removals, got %v", cert.Removed)
	}
	if !in.Verify(cert) {
		t.Fatal("certificate must verify")
	}
	// 篡改:少移除一个。
	bad := *cert
	bad.Removed = cert.Removed[:1]
	if in.Verify(&bad) {
		t.Fatal("tampered removal set must not verify")
	}
	// 篡改:删掉一条下界见证。
	bad2 := *cert
	bad2.Lower = cert.Lower[:len(cert.Lower)-1]
	if in.Verify(&bad2) {
		t.Fatal("incomplete lower bound must not verify")
	}
	// 篡改:伪造见证(来源相同)。
	bad3 := *cert
	lw := append([]SubsetWitness(nil), cert.Lower...)
	lw[0].Witness.B = lw[0].Witness.A
	bad3.Lower = lw
	if in.Verify(&bad3) {
		t.Fatal("forged witness must not verify")
	}
}

// 小实例独立穷举:MinRepair 与对全体标签子集的暴力枚举交叉核对,
// 并对每个实例独立验证证书。
func TestExhaustiveCrossCheck(t *testing.T) {
	rng := rand.New(rand.NewSource(42))
	for trial := 0; trial < 300; trial++ {
		nv := 1 + rng.Intn(2)
		in := &Instance{VarNames: make([]string, nv), Domain: make([]int, nv)}
		for i := range in.VarNames {
			in.VarNames[i] = string(rune('x' + i))
			in.Domain[i] = 2 + rng.Intn(2)
		}
		nl := 2 + rng.Intn(5)
		for i := 0; i < nl; i++ {
			in.Labels = append(in.Labels, Label{
				Name:   string(rune('a' + rng.Intn(3))),
				Gen:    1 + rng.Intn(2),
				Source: string(rune('A' + rng.Intn(2))),
			})
		}
		lit := func() Literal {
			return Literal{Var: rng.Intn(nv), Val: rng.Intn(3)}
		}
		for c := 0; c < rng.Intn(3); c++ {
			var cl Clause
			for m := 0; m < 1+rng.Intn(2); m++ {
				cl = append(cl, lit())
			}
			in.Clauses = append(in.Clauses, cl)
		}
		for v := 0; v < 3; v++ {
			for r := 0; r < rng.Intn(4); r++ {
				var mr MergeRange
				for m := 0; m < 1+rng.Intn(3); m++ {
					mr.Labels = append(mr.Labels, rng.Intn(nl))
				}
				for m := 0; m < rng.Intn(3); m++ {
					mr.Guard = append(mr.Guard, lit())
				}
				in.Views[v] = append(in.Views[v], mr)
			}
		}
		cert := in.MinRepair()
		if !in.Verify(cert) {
			t.Fatalf("trial %d: certificate failed to verify", trial)
		}
		// 独立暴力:按基数升序枚举全体标签的所有子集。
		all := make([]int, nl)
		for i := range all {
			all[i] = i
		}
		best := -1
		for k := 0; k <= nl && best < 0; k++ {
			for _, s := range combinations(all, k) {
				if in.FindViolation(removedSet(s), nil) == nil {
					best = k
					break
				}
			}
		}
		if best != len(cert.Removed) {
			t.Fatalf("trial %d: MinRepair=%d brute=%d", trial, len(cert.Removed), best)
		}
	}
}

// 大输入每次变更的实际比较数:全量复查 vs 只重算变更视图的增量复查。
func TestLargeInputComparisonCounts(t *testing.T) {
	const nLabels, nRanges = 900, 300
	in := &Instance{VarNames: []string{"x"}, Domain: []int{3}}
	for i := 0; i < nLabels; i++ {
		in.Labels = append(in.Labels, Label{
			Name:   "n" + string(rune('0'+i%10)) + string(rune('a'+i%26)),
			Gen:    i / 150,
			Source: string(rune('A' + i%3)),
		})
	}
	for v := 0; v < 3; v++ {
		for j := 0; j < nRanges; j++ {
			mr := MergeRange{Guard: Guard{{Var: 0, Val: j % 3}}}
			seen := map[int]bool{}
			for _, lb := range []int{(j*3 + v) % nLabels, (j*7 + 1) % nLabels, (j*11 + 2) % nLabels} {
				if !seen[lb] {
					seen[lb] = true
					mr.Labels = append(mr.Labels, lb)
				}
			}
			in.Views[v] = append(in.Views[v], mr)
		}
	}
	c := NewChecker(in)
	_ = c.AnyViolation()
	full := c.Stats.Comparisons

	// 处置变更:只改视图1的 5 个已公布归并范围。
	rs := append([]MergeRange(nil), in.Views[1]...)
	for j := 0; j < 5; j++ {
		rs[j] = MergeRange{Labels: []int{j, j + 100}, Guard: Guard{{Var: 0, Val: 0}}}
	}
	in.SetViewRanges(1, rs)
	before := c.Stats.Comparisons
	_ = c.AnyViolation()
	inc := c.Stats.Comparisons - before

	t.Logf("标签=%d 每视图范围=%d 全量比较=%d 单次变更增量比较=%d", nLabels, nRanges, full, inc)
	if inc <= 0 || inc >= full {
		t.Fatalf("incremental recheck must be cheaper than full: full=%d inc=%d", full, inc)
	}
	if want := full / 3; inc > want*2 {
		t.Fatalf("incremental should be ~1/3 of full, got inc=%d full=%d", inc, full)
	}
}
