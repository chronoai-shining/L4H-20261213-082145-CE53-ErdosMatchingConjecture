import Target
import ErdosMatchingAttainment

open ErdosMatching

theorem frozen_erdos_matching_attainment :
    ∀ (n r k : ℕ), 3 ≤ r → 0 < k → r*k ≤ n →
      let admissible : Finset (Finset (Fin n)) → Prop := fun edges =>
        (∀ edge ∈ edges, edge.card = r) ∧
          ¬ (∃ matching : Finset (Finset (Fin n)),
            matching ⊆ edges ∧ matching.card = k ∧
              (∀ edge ∈ matching, ∀ other ∈ matching, edge ≠ other → Disjoint edge other))
      let bound := max (Nat.choose (r*k-1) r)
        (Nat.choose n r - Nat.choose (n-(k-1)) r)
      ∃ edges : Finset (Finset (Fin n)), admissible edges ∧ edges.card = bound := by
  intro n r k hr hk size
  obtain ⟨F,hUniform,hNoMatching,hCard⟩ := erdos_matching_threshold_attained
    (k := r) (t := k) (by omega) hk size
  exact ⟨F,⟨hUniform,hNoMatching⟩,hCard⟩

#print axioms frozen_erdos_matching_attainment
