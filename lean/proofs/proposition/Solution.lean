-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest12
import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
import D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14

open scoped BigOperators
open D5.S3.Combinatorics.EdgeLabeling

private theorem common_weight_zero {D : Digraph (Fin 12)} {f : Fin 12 → ℤ} {k : ℤ}
    (hb : Set.BijOn f Set.univ (Set.Icc (1 : ℤ) 12))
    (hk : ∀ v, DDMOGOrder12.weight D f v = k) : k = 0 := by
  classical
  have hbalance : (∑ v, f v * DDMOGOrder12.weight D f v) = 0 := by
    simp only [DDMOGOrder12.weight, Set.mem_ofPred_eq, mul_sub, Finset.mul_sum,
      Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split <;> simp [mul_comm]
  have hsum : 0 < ∑ v, f v := by
    refine Finset.sum_pos (fun v _ => ?_) Finset.univ_nonempty
    have hv := (hb.mapsTo (Set.mem_univ v)).1
    omega
  simp only [hk, ← Finset.sum_mul] at hbalance
  exact (mul_eq_zero.mp hbalance).resolve_left (ne_of_gt hsum)

private theorem label_iff (D : Digraph (Fin 12)) (f : Fin 12 → ℤ) :
    DDMOGOrder12.IsDDMLabeling D f ↔ AceskaLortRippergerSparsest14.IsDDMLabeling D f := by
  constructor
  · rintro ⟨hb, k, hk⟩
    have hz := common_weight_zero hb hk
    exact ⟨by simpa only [AceskaLortRippergerSparsest14.IsConsecutiveLabeling,
      Fintype.card_fin, Nat.cast_ofNat] using hb, 0, fun v => (hk v).trans hz⟩
  · intro hf
    exact ⟨by simpa only [AceskaLortRippergerSparsest14.IsConsecutiveLabeling,
      Fintype.card_fin, Nat.cast_ofNat] using hf.1, 0, DDMOGSparsest24.weight_eq_zero hf⟩

-- Two copies of K_{3,3}, with label triples (1,5,6), (2,8,10) and (3,9,12), (4,7,11).
-- In each triple the third label is the sum of the first two.
private def baselineArcs : Finset (Fin 12 × Fin 12) :=
  {(0, 1), (0, 7), (9, 0), (4, 1), (4, 7), (9, 4), (1, 5), (7, 5), (5, 9),
   (2, 3), (2, 6), (10, 2), (8, 3), (8, 6), (10, 8), (3, 11), (6, 11), (11, 10)}

private def baselineGraph : Digraph (Fin 12) :=
  ⟨fun u v => (u, v) ∈ baselineArcs⟩

private def baselineLabels (v : Fin 12) : ℤ := (v.val : ℤ) + 1

private theorem baseline_oriented : Std.Asymm baselineGraph.Adj := by
  apply asymm_def.mpr
  change ∀ u v : Fin 12, (u, v) ∈ baselineArcs → (v, u) ∉ baselineArcs
  decide +kernel

private theorem baseline_no_isolates : ∀ v, ∃ w, baselineGraph.toSimpleGraphInclusive.Adj v w := by
  have h : ∀ v : Fin 12, ∃ w : Fin 12, (v, w) ∈ baselineArcs ∨ (w, v) ∈ baselineArcs := by
    decide +kernel
  intro v
  obtain ⟨w, hw⟩ := h v
  exact ⟨w, (DDMOGSparsest24.underlying_adj_iff baseline_oriented v w).mpr hw⟩

private theorem baseline_labels :
    Set.BijOn baselineLabels Set.univ (Set.Icc (1 : ℤ) 12) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v _
    change 1 ≤ (v.val : ℤ) + 1 ∧ (v.val : ℤ) + 1 ≤ 12
    have := v.isLt
    omega
  · intro u _ v _ huv
    apply Fin.ext
    change (u.val : ℤ) + 1 = (v.val : ℤ) + 1 at huv
    omega
  · intro i hi
    change 1 ≤ i ∧ i ≤ 12 at hi
    have hiNat : (i - 1).toNat < 12 := by omega
    refine ⟨⟨(i - 1).toNat, hiNat⟩, Set.mem_univ _, ?_⟩
    change ((i - 1).toNat : ℤ) + 1 = i
    omega

private def baselineWeight (v : Fin 12) : ℤ :=
  (∑ u : Fin 12, if (u, v) ∈ baselineArcs then baselineLabels u else 0) -
    (∑ u : Fin 12, if (v, u) ∈ baselineArcs then baselineLabels u else 0)

private theorem baseline_weights : ∀ v, DDMOGOrder12.weight baselineGraph baselineLabels v = 0 := by
  have h : ∀ v : Fin 12, baselineWeight v = 0 := by decide +kernel
  intro v
  suffices DDMOGOrder12.weight baselineGraph baselineLabels v = baselineWeight v from
    this.trans (h v)
  classical
  simp only [DDMOGOrder12.weight, baselineWeight, Set.mem_ofPred_eq, baselineGraph]
  congr 1
  · apply Finset.sum_congr rfl
    intro u _
    by_cases hArc : (u, v) ∈ baselineArcs <;> simp [hArc]
  · apply Finset.sum_congr rfl
    intro u _
    by_cases hArc : (v, u) ∈ baselineArcs <;> simp [hArc]

private theorem baseline_count : DDMOGOrder12.arcCount baselineGraph = 18 := by
  classical
  unfold DDMOGOrder12.arcCount
  rw [Fintype.card_subtype]
  have hArcs : Finset.univ.filter (fun e : Fin 12 × Fin 12 =>
      baselineGraph.Adj e.1 e.2) = baselineArcs := by
    ext e
    simp [baselineGraph]
  rw [hArcs]
  decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  classical
  constructor
  · simpa only [DDMOGOrder12.arcCounts, DDMOGOrder12.arcCount,
      AceskaLortRippergerSparsest14.edgeCount, label_iff] using
        DDMOGSparsest12.connectedArcCounts12_isLeast
  · constructor
    · exact ⟨baselineGraph, baselineLabels, baseline_oriented, baseline_no_isolates,
        ⟨baseline_labels, 0, baseline_weights⟩, baseline_count⟩
    · rintro m ⟨D, f, ho, hn, hf, rfl⟩
      have hdegree (v : Fin 12) : 0 < D.toSimpleGraphInclusive.degree v :=
        (SimpleGraph.degree_pos_iff_exists_adj _ _).mpr (hn v)
      have h := (DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount D f ho
        ((label_iff D f).mp hf) hdegree).1
      simp only [Fintype.card_fin] at h
      change 18 ≤ AceskaLortRippergerSparsest14.edgeCount D
      omega
