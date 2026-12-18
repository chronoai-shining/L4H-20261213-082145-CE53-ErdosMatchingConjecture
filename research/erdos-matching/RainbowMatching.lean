import Mathlib

namespace ErdosMatching

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def uniform {n : ℕ} (k : ℕ) (F : Family n) : Prop :=
  ∀ A ∈ F, A.card = k

def rainbow {n t : ℕ} (F : Fin t → Family n) : Prop :=
  ∃ e : Fin t → Finset (Fin n), (∀ i, e i ∈ F i) ∧
    ∀ i j, i ≠ j → Disjoint (e i) (e j)

def threshold (n k t : ℕ) : ℕ :=
  max ((k*t-1).choose k) (n.choose k - (n-(t-1)).choose k)

def rainbowMatchingConjecture : Prop :=
  ∀ n k t : ℕ, 2 ≤ k → 2 ≤ t → k*t ≤ n → ∀ F : Fin t → Family n,
    (∀ i, uniform k (F i)) → (∀ i, threshold n k t < (F i).card) → rainbow F

private theorem allUniform_card (n k : ℕ) :
    (Finset.univ.powersetCard k : Family n).card = n.choose k := by
  simp [Finset.card_powersetCard]

private theorem complementFamily_disjoint {k : ℕ} {A B : Family (2*k)}
    (cross : ∀ a ∈ A, ∀ b ∈ B, ¬ Disjoint a b) :
    Disjoint A (B.image (fun b => bᶜ)) := by
  refine Finset.disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨b,member,rfl⟩ := Finset.mem_image.mp hb
  exact cross bᶜ ha b member disjoint_compl_left

theorem two_colors_at_twice_uniformity {k : ℕ} {A B : Family (2*k)}
    (hA : uniform k A) (hB : uniform k B)
    (cross : ∀ a ∈ A, ∀ b ∈ B, ¬ Disjoint a b) :
    A.card + B.card ≤ (2*k).choose k := by
  classical
  have aAll : A ⊆ (Finset.univ.powersetCard k : Family (2*k)) := by
    intro a ha
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA a ha⟩
  have bAll : B.image (fun b => bᶜ) ⊆ (Finset.univ.powersetCard k : Family (2*k)) := by
    intro b hb
    obtain ⟨c,member,rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, hB c member, Fintype.card_fin]
    omega
  have bound := Finset.card_le_card (Finset.union_subset aAll bAll)
  rw [Finset.card_union_of_disjoint (complementFamily_disjoint cross),
    Finset.card_image_of_injective _ (Function.LeftInverse.injective compl_compl),
    allUniform_card] at bound
  exact bound

private theorem twice_middle_choose {k : ℕ} (positive : 0 < k) :
    (2*k).choose k = 2 * (2*k-1).choose k := by
  have decomp : 2*k = (2*k-1)+1 := by omega
  have ksplit : k = (k-1)+1 := by omega
  have pascal : (2*k).choose k = (2*k-1).choose (k-1) + (2*k-1).choose k := by
    simpa only [← decomp, ← ksplit] using Nat.choose_succ_succ' (2*k-1) (k-1)
  have symmetry : (2*k-1).choose (k-1) = (2*k-1).choose k := by
    have h : 2*k-1-k = k-1 := by omega
    simpa only [h] using Nat.choose_symm (show k ≤ 2*k-1 by omega)
  rw [pascal, symmetry]
  omega

theorem rainbow_two_colors_at_twice_uniformity {k : ℕ} (positive : 0 < k)
    (F : Fin 2 → Family (2*k)) (hUniform : ∀ i, uniform k (F i))
    (large : ∀ i, threshold (2*k) k 2 < (F i).card) : rainbow F := by
  have half : (2*k-1).choose k ≤ threshold (2*k) k 2 := by
    unfold threshold
    rw [mul_comm k 2]
    exact le_max_left _ _
  by_contra noRainbow
  have cross : ∀ a ∈ F 0, ∀ b ∈ F 1, ¬ Disjoint a b := by
    intro a ha b hb hab
    apply noRainbow
    refine ⟨![a,b], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ha
      · exact hb
    · intro i j different
      fin_cases i <;> fin_cases j
      · exact (different rfl).elim
      · exact hab
      · exact hab.symm
      · exact (different rfl).elim
  have bound := two_colors_at_twice_uniformity (hUniform 0) (hUniform 1) cross
  rw [twice_middle_choose positive] at bound
  have a := half.trans_lt (large 0)
  have b := half.trans_lt (large 1)
  omega

end ErdosMatching

#print axioms ErdosMatching.rainbow_two_colors_at_twice_uniformity
