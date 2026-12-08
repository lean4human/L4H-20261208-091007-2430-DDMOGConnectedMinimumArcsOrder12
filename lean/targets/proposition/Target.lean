import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open scoped BigOperators

open Classical in
/-- The incoming label sum minus the outgoing label sum. -/
noncomputable def DDMOGOrder12.weight (D : Digraph (Fin 12)) (f : Fin 12 → ℤ)
    (v : Fin 12) : ℤ :=
  (∑ u, if u ∈ {u | D.Adj u v} then f u else 0) -
    (∑ u, if u ∈ {u | D.Adj v u} then f u else 0)

open Classical in
/-- Count each directed arc once. -/
noncomputable def DDMOGOrder12.arcCount (D : Digraph (Fin 12)) : ℕ :=
  Fintype.card {e : Fin 12 × Fin 12 // D.Adj e.1 e.2}

/-- The labels are consecutive and bijective, with a common integer weight. -/
def DDMOGOrder12.IsDDMLabeling (D : Digraph (Fin 12)) (f : Fin 12 → ℤ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc (1 : ℤ) 12) ∧ ∃ k : ℤ, ∀ v, weight D f v = k

/-- Asymmetry excludes loops and opposite arcs. The condition is on the underlying graph. -/
def DDMOGOrder12.arcCounts (condition : SimpleGraph (Fin 12) → Prop) : Set ℕ :=
  {m | ∃ (D : Digraph (Fin 12)) (f : Fin 12 → ℤ),
    Std.Asymm D.Adj ∧ condition D.toSimpleGraphInclusive ∧
      IsDDMLabeling D f ∧ arcCount D = m}

/-- Question 1.15 at order 12 and the comparison with Theorem 1.14 and Table 2. -/
def wishpool_target_prop : Prop :=
  IsLeast (DDMOGOrder12.arcCounts SimpleGraph.Connected) 19 ∧
    IsLeast (DDMOGOrder12.arcCounts (fun G => ∀ v, ∃ w, G.Adj v w)) 18
