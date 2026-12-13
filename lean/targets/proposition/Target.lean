import Mathlib

def wishpool_target_prop : Prop := (
∀ (n r k : ℕ), 3 ≤ r → 0 < k → r * k ≤ n →
  let admissible : Finset (Finset (Fin n)) → Prop := fun edges =>
    (∀ edge ∈ edges, edge.card = r) ∧
      ¬ (∃ matching : Finset (Finset (Fin n)),
        matching ⊆ edges ∧ matching.card = k ∧
          (∀ edge ∈ matching, ∀ other ∈ matching, edge ≠ other → Disjoint edge other))
  let bound := max (Nat.choose (r * k - 1) r)
    (Nat.choose n r - Nat.choose (n - (k - 1)) r)
  (∀ edges : Finset (Finset (Fin n)), admissible edges → edges.card ≤ bound) ∧
    (∃ edges : Finset (Finset (Fin n)), admissible edges ∧ edges.card = bound)
)
