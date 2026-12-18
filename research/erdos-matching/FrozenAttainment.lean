import Target
import ErdosMatchingPartition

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


theorem frozen_erdos_matching_partition_boundary :
    ∀ (n r k : ℕ), 3 ≤ r → 0 < k → n = k*r →
      let admissible : Finset (Finset (Fin n)) → Prop := fun edges =>
        (∀ edge ∈ edges, edge.card = r) ∧
          ¬ (∃ matching : Finset (Finset (Fin n)),
            matching ⊆ edges ∧ matching.card = k ∧
              (∀ edge ∈ matching, ∀ other ∈ matching, edge ≠ other → Disjoint edge other))
      let bound := max (Nat.choose (r*k-1) r)
        (Nat.choose n r - Nat.choose (n-(k-1)) r)
      (∀ edges : Finset (Finset (Fin n)), admissible edges → edges.card ≤ bound) ∧
        (∃ edges : Finset (Finset (Fin n)), admissible edges ∧ edges.card = bound) := by
  intro n r k hr hk hn
  subst n
  constructor
  · intro edges admissible
    have h := erdos_matching_upper_on_partition_boundary (by omega : 0 < r) hk
      edges admissible.1 admissible.2
    have same : (k*r-1).choose r = (r*k-1).choose r := by rw [Nat.mul_comm k r]
    exact h.trans (same.le.trans (le_max_left _ _))
  · exact frozen_erdos_matching_attainment (k*r) r k hr hk (by rw [Nat.mul_comm])

#print axioms frozen_erdos_matching_partition_boundary
