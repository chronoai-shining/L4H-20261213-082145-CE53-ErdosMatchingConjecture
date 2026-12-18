import ErdosMatchingAttainment

open scoped BigOperators

namespace ErdosMatching

private theorem perm_maps_finset {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (equalCard : A.card = B.card) :
    ∃ e : Equiv.Perm α, A.map e.toEmbedding = B := by
  let matchOn : ↥(A : Set α) ≃ ↥(B : Set α) :=
    Fintype.equivOfCardEq (by simpa using equalCard)
  have complementCard : Fintype.card ↥((A : Set α)ᶜ) = Fintype.card ↥((B : Set α)ᶜ) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set]
    simp [equalCard]
  let matchOff := Fintype.equivOfCardEq complementCard
  let extension := (Equiv.Set.compl matchOn).symm matchOff
  refine ⟨extension.val, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    change extension.val a ∈ B
    rw [extension.property ⟨a,ha⟩]
    exact (matchOn ⟨a,ha⟩).property
  · intro hx
    obtain ⟨a,ha⟩ := matchOn.surjective ⟨x,hx⟩
    apply Finset.mem_map.mpr
    refine ⟨a,a.property,?_⟩
    change extension.val a = x
    rw [extension.property a, ha]

private def chunkEmbedding {r t : ℕ} (i : Fin t) : Fin r ↪ Fin (t*r) :=
  ⟨fun j => finProdFinEquiv (i,j), fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩

private def edge {r t : ℕ} (σ : Equiv.Perm (Fin (t*r))) (i : Fin t) : Finset (Fin (t*r)) :=
  Finset.univ.map ((chunkEmbedding i).trans σ.toEmbedding)

private theorem edge_card {r t : ℕ} (σ : Equiv.Perm (Fin (t*r))) (i : Fin t) :
    (edge σ i).card = r := by simp [edge]

private theorem edge_disjoint {r t : ℕ} (σ : Equiv.Perm (Fin (t*r))) {i j : Fin t}
    (ne : i ≠ j) : Disjoint (edge σ i) (edge σ j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hx
  obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hy
  exact ne (congrArg Prod.fst (finProdFinEquiv.injective (σ.injective (ha.trans hb.symm))))

private def fiber {r t : ℕ} (i : Fin t) (A : Finset (Fin (t*r))) :
    Finset (Equiv.Perm (Fin (t*r))) :=
  Finset.univ.filter (fun σ => edge σ i = A)

private theorem equal_fibers {r t : ℕ} (i : Fin t) (A B : Finset (Fin (t*r)))
    (equalCard : A.card = B.card) : (fiber i A).card = (fiber i B).card := by
  obtain ⟨τ, mapped⟩ := perm_maps_finset A B equalCard
  let e : Equiv.Perm (Fin (t*r)) ≃ Equiv.Perm (Fin (t*r)) :=
    ⟨fun σ => σ.trans τ, fun σ => σ.trans τ.symm,
      by intro σ; ext x; simp,
      by intro σ; ext x; simp⟩
  apply Finset.card_bijective e e.bijective
  intro σ
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  have rearrange : edge (e σ) i = (edge σ i).map τ.toEmbedding := by
    rw [edge, edge, Finset.map_map]
    rfl
  rw [rearrange, ← mapped]
  exact (Finset.map_injective τ.toEmbedding).eq_iff.symm

theorem erdos_matching_upper_on_partition_boundary {r t : ℕ}
    (hr : 0 < r) (ht : 0 < t) (F : Family (t*r))
    (uniformity : uniform r F) (noMatch : ¬matchingOfSize F t) :
    F.card ≤ (t*r-1).choose r := by
  classical
  let U : Family (t*r) := Finset.univ.powersetCard r
  let weight (i : Fin t) := (fiber (r := r) i (edge (Equiv.refl (Fin (t*r))) i)).card
  have total (S : Family (t*r)) (uniformS : uniform r S) (i : Fin t) :
      (Finset.univ.filter fun σ => edge σ i ∈ S).card = S.card * weight i := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ S (fun σ => edge σ i)]
    apply Finset.sum_const_nat
    intro A ha
    exact equal_fibers i A _ ((uniformS A ha).trans (edge_card _ _).symm)
  have totalU (i : Fin t) : Fintype.card (Equiv.Perm (Fin (t*r))) =
      (t*r).choose r * weight i := by
    have all : ∀ σ, edge σ i ∈ U := fun σ =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, edge_card σ i⟩
    have sum := total U (fun _ ha => (Finset.mem_powersetCard.mp ha).2) i
    simpa [all, U, Finset.card_powersetCard] using sum
  have injective (σ : Equiv.Perm (Fin (t*r))) : Function.Injective (edge σ) := by
    intro i j equality
    by_contra hn
    have pos : 0 < (edge σ i).card := (edge_card σ i).symm ▸ hr
    obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
    exact Finset.disjoint_left.mp (edge_disjoint σ hn) ha (equality ▸ ha)
  have perPermutation (σ : Equiv.Perm (Fin (t*r))) :
      (Finset.univ.filter fun i => edge σ i ∈ F).card ≤ t-1 := by
    have missing : ∃ i, edge σ i ∉ F := by
      by_contra! everyone
      apply noMatch
      refine ⟨Finset.univ.image (edge σ), ?_, ?_, ?_⟩
      · intro a ha
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
        exact everyone i
      · rw [Finset.card_image_of_injective _ (injective σ)]
        simp
      · intro a ha b hb ne
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
        exact edge_disjoint σ (fun h => ne (congrArg (edge σ) h))
    obtain ⟨i, lacking⟩ := missing
    have proper : (Finset.univ.filter fun i => edge σ i ∈ F) ⊂ Finset.univ := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.subset_univ _, ?_⟩
      intro h
      have member : i ∈ Finset.univ.filter (fun j => edge σ j ∈ F) :=
        h.symm ▸ Finset.mem_univ i
      exact lacking (Finset.mem_filter.mp member).2
    have small := Finset.card_lt_card proper
    simpa using (show (Finset.univ.filter fun i => edge σ i ∈ F).card ≤ t-1 by
      simp only [Finset.card_univ, Fintype.card_fin] at small
      omega)
  let W : ℕ := ∑ i, weight i
  have allWeights : (t*r).choose r * W = t * Fintype.card (Equiv.Perm (Fin (t*r))) := by
    change (t*r).choose r * (∑ i, weight i) = _
    rw [Finset.mul_sum]
    simp only [← totalU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id]
  have fit : F.card * W ≤ Fintype.card (Equiv.Perm (Fin (t*r))) * (t-1) := by
    change F.card * (∑ i, weight i) ≤ _
    rw [Finset.mul_sum]
    have countByIndex (i : Fin t) :
        F.card * weight i = ∑ σ : Equiv.Perm (Fin (t*r)), (if edge σ i ∈ F then 1 else 0) := by
      rw [Finset.sum_boole]
      exact (total F uniformity i).symm
    simp_rw [countByIndex]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_boole]
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin (t*r)), (t-1) :=
        Finset.sum_le_sum fun σ _ => perPermutation σ
      _ = _ := by simp
  have weightPositive : 0 < W := by
    have permPositive : 0 < Fintype.card (Equiv.Perm (Fin (t*r))) := Fintype.card_pos
    by_contra! h
    have eq : W = 0 := by omega
    rw [eq,mul_zero] at allWeights
    exact (Nat.ne_of_gt (Nat.mul_pos ht permPositive)) allWeights.symm
  have cover : t * F.card ≤ (t*r).choose r * (t-1) := by
    refine Nat.le_of_mul_le_mul_right (c := W) ?_ weightPositive
    calc
      (t*F.card)*W = t*(F.card*W) := by ring
      _ ≤ t*(Fintype.card (Equiv.Perm (Fin (t*r))) * (t-1)) := Nat.mul_le_mul_left _ fit
      _ = ((t*r).choose r * (t-1))*W := by
        rw [← mul_assoc, ← allWeights]
        ring
  have chooseIdentity : ((t*r-1).choose r) * t = (t*r).choose r * (t-1) := by
    have tn : t*r-1+1 = t*r := by have := Nat.mul_pos ht hr; omega
    have tm : t*r-r = (t-1)*r := by rw [Nat.sub_mul, one_mul]
    have c := Nat.choose_mul_succ_eq (t*r-1) r
    rw [tn, tm] at c
    apply Nat.eq_of_mul_eq_mul_right hr
    calc
      ((t*r-1).choose r * t)*r = (t*r-1).choose r * (t*r) := by ring
      _ = (t*r).choose r * ((t-1)*r) := c
      _ = ((t*r).choose r * (t-1))*r := by ring
  rw [← chooseIdentity, mul_comm t] at cover
  exact Nat.le_of_mul_le_mul_right cover ht

end ErdosMatching

#print axioms ErdosMatching.erdos_matching_upper_on_partition_boundary
