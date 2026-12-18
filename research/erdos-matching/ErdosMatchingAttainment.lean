import RainbowMatching

open scoped BigOperators

namespace ErdosMatching

def matchingOfSize {n : ℕ} (F : Family n) (t : ℕ) : Prop :=
  ∃ M : Family n, M ⊆ F ∧ M.card = t ∧
    ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b

private theorem support_construction {n k t : ℕ} (positive : 0 < k*t)
    (S : Finset (Fin n)) (hs : S.card = k*t-1) :
    uniform k (S.powersetCard k) ∧ ¬matchingOfSize (S.powersetCard k) t ∧
      (S.powersetCard k).card = (k*t-1).choose k := by
  refine ⟨fun a ha => (Finset.mem_powersetCard.mp ha).2, ?_, by rw [Finset.card_powersetCard, hs]⟩
  rintro ⟨M, sub, card, disj⟩
  have union_subset : M.biUnion id ⊆ S := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_powersetCard.mp (sub ha)).1 hax
  have pairwise : (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro a ha b hb ne
    exact disj a ha b hb ne
  have count : (M.biUnion id).card = t*k := by
    rw [Finset.card_biUnion pairwise]
    calc
      (∑ a ∈ M, (id a).card) = ∑ _a ∈ M, k :=
        Finset.sum_congr rfl fun a ha => (Finset.mem_powersetCard.mp (sub ha)).2
      _ = t*k := by simp [card]
  have bound := Finset.card_le_card union_subset
  rw [count,hs,mul_comm t k] at bound
  omega

private theorem hitting_construction {n k t : ℕ}
    (positive : 0 < t) (S : Finset (Fin n)) (hs : S.card = t-1) :
    let F : Family n := Finset.univ.powersetCard k \ Sᶜ.powersetCard k
    uniform k F ∧ ¬matchingOfSize F t ∧ F.card = n.choose k - (n-(t-1)).choose k := by
  classical
  let F : Family n := Finset.univ.powersetCard k \ Sᶜ.powersetCard k
  have hF : uniform k F := fun a ha => (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp ha).1).2
  have hmeet : ∀ a ∈ F, 1 ≤ (a ∩ S).card := by
    intro a ha
    apply Finset.card_pos.mpr
    by_contra hn
    apply (Finset.mem_sdiff.mp ha).2
    refine Finset.mem_powersetCard.mpr ⟨?_, hF a ha⟩
    intro x hx
    exact Finset.mem_compl.mpr fun h => hn ⟨x, Finset.mem_inter.mpr ⟨hx,h⟩⟩
  have count : F.card = n.choose k - (n-(t-1)).choose k := by
    have inc : Sᶜ.powersetCard k ⊆ (Finset.univ.powersetCard k : Family n) := by
      intro a ha
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp ha).2⟩
    dsimp only [F]
    rw [Finset.card_sdiff_of_subset inc, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Finset.card_compl, Fintype.card_fin, hs]
  refine ⟨hF, ?_, count⟩
  rintro ⟨M,sub,card,disj⟩
  have pairwise : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ S) := by
    intro a ha b hb ne
    exact (disj a ha b hb ne).mono (Finset.inter_subset_left) Finset.inter_subset_left
  have union_subset : M.biUnion (fun a => a ∩ S) ⊆ S := by
    intro x hx
    obtain ⟨a,_,has⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp has).2
  have lower : t ≤ (M.biUnion (fun a => a ∩ S)).card := by
    rw [Finset.card_biUnion pairwise]
    calc
      t = ∑ _a ∈ M, 1 := by simp [card]
      _ ≤ ∑ a ∈ M, (a ∩ S).card := Finset.sum_le_sum fun a ha => hmeet a (sub ha)
  have bound := lower.trans (Finset.card_le_card union_subset)
  rw [hs] at bound
  omega

theorem erdos_matching_threshold_attained {n k t : ℕ}
    (hk : 0 < k) (ht : 0 < t) (size : k*t ≤ n) :
    ∃ F : Family n, uniform k F ∧ ¬matchingOfSize F t ∧ F.card = threshold n k t := by
  classical
  have first : k*t-1 ≤ n := by omega
  have second : t-1 ≤ n := by
    have h : t ≤ k*t := Nat.le_mul_of_pos_left t hk
    omega
  obtain ⟨S, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := k*t-1) (by simpa using first)
  obtain ⟨R, _, hr⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := t-1) (by simpa using second)
  have support := support_construction (Nat.mul_pos hk ht) S hs
  have hitting := hitting_construction (k := k) ht R hr
  by_cases edge : n.choose k - (n-(t-1)).choose k ≤ (k*t-1).choose k
  · exact ⟨S.powersetCard k, support.1, support.2.1,
      support.2.2.trans (max_eq_left edge).symm⟩
  · exact ⟨Finset.univ.powersetCard k \ Rᶜ.powersetCard k, hitting.1, hitting.2.1,
      hitting.2.2.trans (max_eq_right (le_of_not_ge edge)).symm⟩

end ErdosMatching

#print axioms ErdosMatching.erdos_matching_threshold_attained
