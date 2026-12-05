module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03429.MCMClasses

/-!
# Exact Counting of Independent Models, Complete Components, and MCMs

This module formalizes the exact counting formulas for strongly independent spin models
$\mathcal{N}_{\mathrm{ind}}(n, r)$, complete components $\mathcal{N}_{\mathrm{CC}}(n, r)$, and MCMs
within a rank-multiplicity equivalence class $\mathcal{N}_{\mathrm{MCM}}(n, \{m_k\})$ from Section
5.2 and Appendix D.3 of Aaron De Clercq, Merijn Moody, and Clélia de Mulatier, *"Modeling Discrete
Data with High-Order Vector Potts Models"* (`arXiv:2606.03429v1`).

## Main declarations

* `numIndepRealModels`, `IsRealIndepModel`, `card_indepRealModels_eq`: exact count of real-valued
  strongly independent spin models of rank $r$ (Appendix D.3).
* `numCCFormula`, `card_completeComponent_eq`, `numCC_paper_counterexample`: exact count
  $\mathcal{N}_{\mathrm{CC}}(n, r)$ of rank-$r$ complete components, the corrected prime-power
  exponent $(m_k - 1)r(n - r)$ in Appendix D.3 Eq. `(906)`, and the $q = 4, n = 2, r = 1$
  counterexample (`6` vs `24`).
* `numMCMInClass`, `card_mcmInClass_eq`, `numMCM_q3_n3_example`: exact count
  $\mathcal{N}_{\mathrm{MCM}}$ of MCMs in a fixed equivalence class (`ppty:NbMCM:inClass`,
  Eq. `eq:Nb_MCM:inClass`) and verification of the $q = 3, n = 3$ partition $\{1, 2\}$ benchmark
  (`117` models).

## Source correspondence

* Section 5.2 (`ppty:NbMCM:inClass`, `eq:Nb_MCM:inClass`): `numMCMInClass`,
  `card_mcmInClass_eq`, `numMCM_q3_n3_example`.
* Appendix D.3 (`app:ppty:NbMCM:inClass`, Eq. `(906)`): `numIndepRealModels`, `IsRealIndepModel`,
  `card_indepRealModels_eq`, `numCCFormula`, `card_completeComponent_eq`,
  `numCC_paper_counterexample`.

## Formalization Notes

* Appendix D.3 Eq. `(906)` prints $\mathcal{N}_{\mathrm{CC}}(n, r) =
  \prod_k p_k^{(m_k - 1)(n^2 - r^2)} \prod_{i=0}^{r-1} \frac{p_k^n - p_k^i}{p_k^r - p_k^i}$ for
  composite $q$, inheriting the exponent error from $\mathcal{N}_q(n, r)$; the true prime-power
  factor is $p_k^{(m_k - 1)r(n - r)}$. At $q = 4, n = 2, r = 1$, there are `6` rank-$1$ complete
  components whereas the printed formula evaluates to `24` (`numCC_paper_counterexample`).
-/

public section

open scoped BigOperators Matrix Nat

namespace Papers.arxiv_2606_03429

/-! ### Helper lemmas for $\mathcal{N}_q(n, r)$ and complete-component bases -/

private lemma numIndepOpTuples_self_pos (q r : ℕ) :
    0 < numIndepOpTuples q r r := by
  rw [numIndepOpTuples_def]
  refine Finset.prod_pos fun p hp ↦ mul_pos
    (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) (Finset.prod_pos fun i hi ↦ ?_)
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (Nat.prime_of_mem_primeFactors hp).one_lt
    (Finset.mem_range.mp hi))

private lemma numIndepOpTuples_eq_zero_of_lt {q n r : ℕ} (hq : 2 ≤ q) (h : n < r) :
    numIndepOpTuples q n r = 0 := by
  rw [numIndepOpTuples_def]
  have hne : q.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  rcases hne with ⟨p, hp⟩
  refine Finset.prod_eq_zero hp ?_
  have h0 : ∏ i ∈ Finset.range r, (p ^ n - p ^ i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr h) (Nat.sub_self _)
  rw [h0, mul_zero]

private def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv x := by simp
  right_inv y := by simp

private lemma card_linearIndependent_of_equiv {q n r : ℕ} [NeZero q]
    {ι : Type*} (e : ι ≃ Fin r) :
    Nat.card {v : ι → InteractionVec q n // LinearIndependent (ZMod q) v} =
      numIndepOpTuples q n r := by
  let eqv : {v : ι → InteractionVec q n // LinearIndependent (ZMod q) v} ≃
      {s : Fin r → InteractionVec q n // LinearIndependent (ZMod q) s} :=
    { toFun := fun v ↦ ⟨v.1 ∘ e.symm, v.2.comp e.symm e.symm.injective⟩
      invFun := fun s ↦ ⟨s.1 ∘ e, s.2.comp e e.injective⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by simp
      right_inv := fun s ↦ Subtype.ext <| funext fun j ↦ by simp }
  rw [Nat.card_congr eqv, card_linearIndependent_eq_numIndepOpTuples]

private lemma card_fiber_const_mul {α β : Type*} [Finite α] [Finite β] (f : α → β) (c : ℕ)
    (hc : ∀ b : β, Nat.card {a : α // f a = b} = c) :
    Nat.card β * c = Nat.card α := by
  classical
  rcases nonempty_fintype β with ⟨_⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp_rw [hc]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]

private lemma isIndependentOpSet_of_linearIndependent {q n : ℕ} [Nontrivial (ZMod q)]
    {ι : Type*} [Fintype ι] {f : ι → InteractionVec q n} (hf : LinearIndependent (ZMod q) f) :
    IsIndependentOpSet (Finset.univ.image f) := by
  classical
  rw [IsIndependentOpSet_def]
  let T := Finset.univ.image f
  let eT : T ≃ ι :=
    { toFun := fun w ↦ Classical.choose (Finset.mem_image.mp w.2)
      invFun := fun i ↦ ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      left_inv := fun w ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp w.2)).2
      right_inv := fun i ↦ hf.injective (Classical.choose_spec
        (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ i)))).2 }
  have hsub : (Subtype.val : T → InteractionVec q n) = f ∘ eT :=
    funext fun w ↦ (Classical.choose_spec (Finset.mem_image.mp w.2)).2.symm
  rw [hsub]
  exact hf.comp eT eT.injective

private lemma linearIndependent_apply_ne_zero {q n : ℕ} [Nontrivial (ZMod q)] {ι : Type*}
    {f : ι → InteractionVec q n} (hf : LinearIndependent (ZMod q) f) (i : ι) : f i ≠ 0 := by
  intro h0
  exact hf.ne_zero i h0

private noncomputable def ccBasisEquiv {q n : ℕ} (hq : 2 ≤ q)
    {C : Finset (InteractionVec q n)} (hC : IsCompleteComponent C) :
    InteractionVec q (modelRank C) ≃ₗ[ZMod q]
      Submodule.span (ZMod q) (C : Set (InteractionVec q n)) := by
  classical
  have hEx := IsCompleteComponent.exists_basis_subset hq hC
  let I := Classical.choose hEx
  have hI := Classical.choose_spec hEx
  have hIC : I ⊆ C := hI.1
  have hIbasis : IsComponentBasis C I := hI.2.1
  have hIcard : I.card = modelRank C := hI.2.2
  have hspan : Submodule.span (ZMod q) (I : Set (InteractionVec q n)) =
      Submodule.span (ZMod q) (C : Set (InteractionVec q n)) :=
    (IsCompleteComponent.span_basis_eq_and_subset hq hC hIbasis).1
  let eI : Fin (modelRank C) ≃ I :=
    (finCastEquiv hIcard.symm).trans (Finset.equivFin I).symm
  let b : Fin (modelRank C) → InteractionVec q n := fun j ↦ (eI j : InteractionVec q n)
  have hb_li : LinearIndependent (ZMod q) b :=
    ((IsIndependentOpSet_def I).mp ((IsComponentBasis_def C I).mp hIbasis).1).comp eI eI.injective
  have hb_range : Set.range b = (I : Set (InteractionVec q n)) := by
    ext x; constructor
    · rintro ⟨j, rfl⟩; exact (eI j).2
    · intro hx; exact ⟨eI.symm ⟨x, hx⟩, by simp [b]⟩
  let V := Submodule.span (ZMod q) (C : Set (InteractionVec q n))
  let phiL : InteractionVec q (modelRank C) →ₗ[ZMod q] V :=
    { toFun := fun c ↦
        ⟨∑ j : Fin (modelRank C), c j • b j,
          Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (hIC (eI j).2))⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| by simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun r c ↦ Subtype.ext <| by simp [Finset.smul_sum, smul_smul] }
  refine LinearEquiv.ofBijective phiL ⟨?_, ?_⟩
  · intro c₁ c₂ hEq
    have hval : ∑ j, (c₁ j - c₂ j) • b j = 0 := by
      have hsub := sub_eq_zero.mpr (congrArg Subtype.val hEq)
      simpa [phiL, sub_smul, Finset.sum_sub_distrib] using hsub
    ext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hb_li _ hval j)
  · rintro ⟨v, hv⟩
    have hv_b : v ∈ Submodule.span (ZMod q) (Set.range b) := by
      rw [hb_range, hspan]; exact hv
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hv_b with ⟨c, hc⟩
    refine ⟨fun j ↦ c j, Subtype.ext ?_⟩
    simpa [phiL, Finsupp.sum_fintype] using hc

private lemma mem_completeComponent_iff_mem_span_ne_zero {q n : ℕ}
    {C : Finset (InteractionVec q n)} (hC : IsCompleteComponent C) (v : InteractionVec q n) :
    v ∈ C ↔ v ∈ Submodule.span (ZMod q) (C : Set (InteractionVec q n)) ∧ v ≠ 0 :=
  ⟨fun hv ↦ ⟨Submodule.subset_span hv,
      fun h0 ↦ zero_notMem_of_isCompleteComponent hC (h0 ▸ hv)⟩,
   fun ⟨hv_span, hv0⟩ ↦ ((hC.mem_span_iff v).mp hv_span).resolve_left hv0⟩

private lemma span_eq_of_linearIndependent_sub {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {C : Finset (InteractionVec q n)} (hC : IsCompleteComponent C)
    {s : Fin (modelRank C) → InteractionVec q n} (hs : LinearIndependent (ZMod q) s)
    (hs_span : ∀ j, s j ∈ Submodule.span (ZMod q) (C : Set (InteractionVec q n))) :
    Submodule.span (ZMod q) (Set.range s) =
      Submodule.span (ZMod q) (C : Set (InteractionVec q n)) := by
  let phiL := ccBasisEquiv hq hC
  let ψ : InteractionVec q (modelRank C) →ₗ[ZMod q] InteractionVec q (modelRank C) :=
    { toFun := fun c ↦ ∑ j, c j • phiL.symm ⟨s j, hs_span j⟩
      map_add' := fun c₁ c₂ ↦ by simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
  have hψ_inj : Function.Injective ψ := by
    intro c₁ c₂ hEq
    have h0 : ψ (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hsum : ∑ j, (c₁ j - c₂ j) • s j = 0 := by
      have hφ := congrArg (fun x ↦ (phiL x).1) h0
      rw [map_zero, ZeroMemClass.coe_zero] at hφ
      simpa [ψ, map_sum, map_smul] using hφ
    ext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hs _ hsum j)
  have hψ_surj : Function.Surjective ψ := (Finite.injective_iff_bijective.mp hψ_inj).2
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hs_span j
  · intro w hw
    rcases hψ_surj (phiL.symm ⟨w, hw⟩) with ⟨c, hc⟩
    have hw_eq : ∑ j, c j • s j = w := by
      have hφ := congrArg (fun x ↦ (phiL x).1) hc
      simpa [ψ, map_sum, map_smul] using hφ
    rw [← hw_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-! ### Section 5.2 & Appendix D.3: Exact model counts (`ppty:NbMCM:inClass`) -/

/-- Closed-form number $\mathcal{N}_{\mathrm{ind}}(n, r)$ of real-valued strongly independent
spin models of rank $r$ in an $n$-spin $q$-state system (Appendix D.3). -/
def numIndepRealModels (q n r : ℕ) : ℕ :=
  if q = 2 then numIndepOpTuples q n r / r ! else numIndepOpTuples q n r / (2 ^ r * r !)

theorem numIndepRealModels_def (q n r : ℕ) :
    numIndepRealModels q n r =
      if q = 2 then numIndepOpTuples q n r / r ! else numIndepOpTuples q n r / (2 ^ r * r !) := by
  rfl

/-- A real-valued strongly independent model of rank $r$: a symmetric union $I \cup (-I)$ generated
by $r$ linearly independent operators. -/
def IsRealIndepModel {q n : ℕ} (r : ℕ) (M : Finset (InteractionVec q n)) : Prop :=
  ∃ s : Fin r → InteractionVec q n,
    LinearIndependent (ZMod q) s ∧ M = Finset.univ.image s ∪ Finset.univ.image (fun j ↦ -s j)

theorem IsRealIndepModel_def {q n : ℕ} (r : ℕ) (M : Finset (InteractionVec q n)) :
    IsRealIndepModel r M ↔
      ∃ s : Fin r → InteractionVec q n,
        LinearIndependent (ZMod q) s ∧
          M = Finset.univ.image s ∪ Finset.univ.image (fun j ↦ -s j) :=
  Iff.rfl

private lemma units_pm_smul_linearIndependent {q n r : ℕ} (s : Fin r → InteractionVec q n)
    (hs : LinearIndependent (ZMod q) s) (sgn : Fin r → Bool) :
    LinearIndependent (ZMod q) (fun j ↦ if sgn j then s j else -s j) := by
  let u : Fin r → (ZMod q)ˣ := fun j ↦ if sgn j then 1 else -1
  have hEq : (fun j ↦ if sgn j then s j else -s j) = fun j ↦ u j • s j := by
    ext j; cases h : sgn j <;> simp [u, h]
  rw [hEq]
  exact hs.units_smul u

private lemma linearIndependent_pm_eq_imp_index {q n r : ℕ} [Nontrivial (ZMod q)]
    {s : Fin r → InteractionVec q n} (hs : LinearIndependent (ZMod q) s)
    {k₁ k₂ : Fin r} {b₁ b₂ : Bool}
    (heq : (if b₁ then s k₁ else -s k₁) = (if b₂ then s k₂ else -s k₂)) : k₁ = k₂ := by
  by_contra hk
  let c : Fin r → ZMod q := fun j ↦
    if j = k₁ then (if b₁ then 1 else -1)
    else if j = k₂ then -(if b₂ then 1 else -1) else 0
  have hc0 : ∑ j : Fin r, c j • s j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ k₂⟩)]
    have hrest : ∑ j ∈ ((Finset.univ : Finset (Fin r)).erase k₁).erase k₂, c j • s j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have h2 := (Finset.mem_erase.mp hj).1
        simp [c, h1, h2]
    rw [hrest, add_zero]
    have hck1 : c k₁ = if b₁ then 1 else -1 := by simp [c]
    have hck2 : c k₂ = -(if b₂ then 1 else -1) := by simp [c, Ne.symm hk]
    rw [hck1, hck2]
    cases b₁ <;> cases b₂ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul, neg_neg] at heq ⊢
    · rw [heq]; abel
    · rw [heq]; abel
    · rw [heq]; abel
    · rw [heq]; abel
  have h10 := (Fintype.linearIndependent_iff.mp hs) c hc0 k₁
  simp only [c, ↓reduceIte] at h10
  cases b₁ <;> simp at h10

/-- Exact counting theorem for real-valued strongly independent models of rank $r$ (Appendix D.3):
$\mathcal{N}_{\mathrm{ind}}(n, r) = \mathcal{N}_q(n, r) / r!$ for $q = 2$ and
$\mathcal{N}_q(n, r) / (2^r r!)$ for $q > 2$. -/
theorem card_indepRealModels_eq {q n r : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (if q = 2 then r ! else 2 ^ r * r !) *
        Nat.card {M : Finset (InteractionVec q n) // IsRealIndepModel r M} =
      numIndepOpTuples q n r ∧
      Nat.card {M : Finset (InteractionVec q n) // IsRealIndepModel r M} =
        numIndepRealModels q n r := by
  classical
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  let Tup := {s : Fin r → InteractionVec q n // LinearIndependent (ZMod q) s}
  let Cls := {M : Finset (InteractionVec q n) // IsRealIndepModel r M}
  let toCls : Tup → Cls := fun s ↦
    ⟨Finset.univ.image s.1 ∪ Finset.univ.image (fun j ↦ -s.1 j), ⟨s.1, s.2, rfl⟩⟩
  have hTup_eq : Nat.card Tup = numIndepOpTuples q n r :=
    card_linearIndependent_eq_numIndepOpTuples q n r
  have hcard_eq : ∀ M : Cls,
      Nat.card {s : Tup // toCls s = M} = if q = 2 then r ! else 2 ^ r * r ! := fun M ↦ by
    rcases M.2 with ⟨s₀, hs₀, hM⟩
    by_cases hq2 : q = 2
    · subst hq2
      simp only [↓reduceIte]
      have hneg : ∀ x : InteractionVec 2 n, -x = x := fun x ↦ by
        ext i; exact CharTwo.neg_eq (x i)
      have hex2 : ∀ (s : Tup), toCls s = M → ∀ j : Fin r, ∃ k : Fin r, s.1 j = s₀ k :=
        fun s hs j ↦ by
          have hj : s.1 j ∈ M.1 := by
            have hj0 : s.1 j ∈ (toCls s).1 := Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            rwa [congrArg Subtype.val hs] at hj0
          rw [hM, Finset.mem_union] at hj
          rcases hj with hj | hj
          · rcases Finset.mem_image.mp hj with ⟨k, _, hk⟩; exact ⟨k, hk.symm⟩
          · rcases Finset.mem_image.mp hj with ⟨k, _, hk⟩
            exact ⟨k, by rw [← hk, hneg]⟩
      let toF2 : Equiv.Perm (Fin r) → {s : Tup // toCls s = M} := fun σ ↦
        ⟨⟨s₀ ∘ σ, hs₀.comp σ σ.injective⟩, Subtype.ext <| by
          rw [hM]; ext v
          simp only [toCls, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and, Function.comp_apply]
          exact ⟨by rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
                    · exact Or.inl ⟨σ j, rfl⟩
                    · exact Or.inr ⟨σ j, by simp [hneg]⟩,
            by rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
               · exact Or.inl ⟨σ.symm k, by simp⟩
               · exact Or.inr ⟨σ.symm k, by simp [hneg]⟩⟩⟩
      let e : Equiv.Perm (Fin r) ≃ {s : Tup // toCls s = M} :=
        { toFun := toF2
          invFun := fun ⟨s, hs⟩ ↦
            let f : Fin r → Fin r := fun j ↦ Classical.choose (hex2 s hs j)
            have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
              apply s.2.injective
              rw [Classical.choose_spec (hex2 s hs j₁), Classical.choose_spec (hex2 s hs j₂)]
              exact congrArg s₀ heq
            Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
          left_inv := fun σ ↦ Equiv.ext fun j ↦
            hs₀.injective (Classical.choose_spec (hex2 (toF2 σ).1 (toF2 σ).2 j)).symm
          right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun j ↦
            (Classical.choose_spec (hex2 s hs j)).symm }
      rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq2]
      have h2ne : (2 : ZMod q) ≠ 0 := by
        intro h0
        have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
        have hle := Nat.le_of_dvd (by decide) hdvd
        omega
      have hpm_ne : ∀ k₁ k₂ : Fin r, ∀ b₁ b₂ : Bool,
          (if b₁ then s₀ k₁ else -s₀ k₁) = (if b₂ then s₀ k₂ else -s₀ k₂) →
            k₁ = k₂ ∧ b₁ = b₂ := by
        intro k₁ k₂ b₁ b₂ heq
        have hk : k₁ = k₂ := linearIndependent_pm_eq_imp_index hs₀ heq
        subst hk; refine ⟨rfl, ?_⟩
        cases b₁ <;> cases b₂ <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢
        · have h2 : (2 : ZMod q) • s₀ k₁ = 0 := by
            rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq.symm
          have := (Fintype.linearIndependent_iff.mp hs₀) (Pi.single k₁ (2 : ZMod q)) (by
            rw [Finset.sum_eq_single k₁ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
              (fun h ↦ absurd (Finset.mem_univ k₁) h)]
            simp [h2]) k₁
          simp [h2ne] at this
        · have h2 : (2 : ZMod q) • s₀ k₁ = 0 := by
            rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq
          have := (Fintype.linearIndependent_iff.mp hs₀) (Pi.single k₁ (2 : ZMod q)) (by
            rw [Finset.sum_eq_single k₁ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
              (fun h ↦ absurd (Finset.mem_univ k₁) h)]
            simp [h2]) k₁
          simp [h2ne] at this
      have hexpm : ∀ (s : Tup), toCls s = M → ∀ j : Fin r,
          ∃ p : Fin r × Bool, s.1 j = if p.2 then s₀ p.1 else -s₀ p.1 := fun s hs j ↦ by
        have hj : s.1 j ∈ M.1 := by
          have hj0 : s.1 j ∈ (toCls s).1 := Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          rwa [congrArg Subtype.val hs] at hj0
        rw [hM, Finset.mem_union] at hj
        rcases hj with hj | hj
        · rcases Finset.mem_image.mp hj with ⟨k, _, hk⟩; exact ⟨(k, true), hk.symm⟩
        · rcases Finset.mem_image.mp hj with ⟨k, _, hk⟩; exact ⟨(k, false), hk.symm⟩
      let toF : Equiv.Perm (Fin r) × (Fin r → Bool) → {s : Tup // toCls s = M} :=
        fun ⟨σ, sgn⟩ ↦
          ⟨⟨fun j ↦ if sgn j then s₀ (σ j) else -s₀ (σ j),
            units_pm_smul_linearIndependent (s₀ ∘ σ) (hs₀.comp σ σ.injective) sgn⟩,
           Subtype.ext <| by
             rw [hM]; ext v
             simp only [toCls, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
             constructor
             · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> cases h : sgn j
               · exact Or.inr ⟨σ j, by simp⟩
               · exact Or.inl ⟨σ j, by simp⟩
               · exact Or.inl ⟨σ j, by simp⟩
               · exact Or.inr ⟨σ j, by simp⟩
             · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> cases h : sgn (σ.symm k)
               · exact Or.inr ⟨σ.symm k, by simp [h]⟩
               · exact Or.inl ⟨σ.symm k, by simp [h]⟩
               · exact Or.inl ⟨σ.symm k, by simp [h]⟩
               · exact Or.inr ⟨σ.symm k, by simp [h]⟩⟩
      let e : Equiv.Perm (Fin r) × (Fin r → Bool) ≃ {s : Tup // toCls s = M} :=
        { toFun := toF
          invFun := fun ⟨s, hs⟩ ↦
            let f : Fin r → Fin r := fun j ↦ (Classical.choose (hexpm s hs j)).1
            let sgn : Fin r → Bool := fun j ↦ (Classical.choose (hexpm s hs j)).2
            have hf_spec : ∀ j, s.1 j = if sgn j then s₀ (f j) else -s₀ (f j) := fun j ↦
              Classical.choose_spec (hexpm s hs j)
            have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
              have h1 := hf_spec j₁; rw [heq] at h1
              have h2 := hf_spec j₂
              have hpm : ∃ b : Bool, s.1 j₁ = if b then s.1 j₂ else -s.1 j₂ := by
                cases hb1 : sgn j₁ <;> cases hb2 : sgn j₂ <;>
                  simp only [hb1, hb2, ↓reduceIte] at h1 h2
                · exact ⟨true, h1.trans h2.symm⟩
                · exact ⟨false, h1.trans (congrArg Neg.neg h2).symm⟩
                · exact ⟨false, by simp [h1, h2]⟩
                · exact ⟨true, h1.trans h2.symm⟩
              rcases hpm with ⟨b, hb⟩
              exact linearIndependent_pm_eq_imp_index s.2 (b₁ := true) (b₂ := b) hb
            (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), sgn)
          left_inv := fun ⟨σ, sgn⟩ ↦ by
            have hspec : ∀ j,
                let p := Classical.choose (hexpm (toF (σ, sgn)).1 (toF (σ, sgn)).2 j)
                p.1 = σ j ∧ p.2 = sgn j := fun j ↦ by
              have h := Classical.choose_spec (hexpm (toF (σ, sgn)).1 (toF (σ, sgn)).2 j)
              exact hpm_ne _ (σ j) _ (sgn j) h.symm
            exact Prod.ext (Equiv.ext fun j ↦ (hspec j).1) (funext fun j ↦ (hspec j).2)
          right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun j ↦
            (Classical.choose_spec (hexpm s hs j)).symm }
      rw [Nat.card_congr e.symm, Nat.card_prod, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, mul_comm]
  have hmul : (if q = 2 then r ! else 2 ^ r * r !) * Nat.card Cls = numIndepOpTuples q n r := by
    rw [mul_comm, ← hTup_eq]
    exact card_fiber_const_mul toCls (if q = 2 then r ! else 2 ^ r * r !) hcard_eq
  refine ⟨hmul, ?_⟩
  have hpos : 0 < if q = 2 then r ! else 2 ^ r * r ! := by
    split_ifs <;> positivity
  change Nat.card Cls = numIndepRealModels q n r
  rw [numIndepRealModels_def]
  have hdiv : numIndepOpTuples q n r / (if q = 2 then r ! else 2 ^ r * r !) = Nat.card Cls := by
    rw [← hmul, Nat.mul_div_right _ hpos]
  split_ifs with hq2
  · simpa [hq2] using hdiv.symm
  · simpa [hq2] using hdiv.symm

/-- Exact closed-form number $\mathcal{N}_{\mathrm{CC}}(n, r)$ of complete components of rank $r$
in an $n$-spin $q$-state system (Appendix D.3, corrected exponent $(m_k - 1)r(n - r)$):
$\mathcal{N}_{\mathrm{CC}}(n, r) = \prod_k p_k^{(m_k - 1)r(n - r)}
\prod_{i=0}^{r-1} \frac{p_k^n - p_k^i}{p_k^r - p_k^i}$. -/
def numCCFormula (q n r : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors,
    p ^ ((q.factorization p - 1) * r * (n - r)) *
      ((∏ i ∈ Finset.range r, (p ^ n - p ^ i)) /
        (∏ i ∈ Finset.range r, (p ^ r - p ^ i)))

theorem numCCFormula_def (q n r : ℕ) :
    numCCFormula q n r =
      ∏ p ∈ q.primeFactors,
        p ^ ((q.factorization p - 1) * r * (n - r)) *
          ((∏ i ∈ Finset.range r, (p ^ n - p ^ i)) /
            (∏ i ∈ Finset.range r, (p ^ r - p ^ i))) := by
  rfl

private theorem card_completeComponent_mul {q n r : ℕ} [NeZero q] (hq : 2 ≤ q) :
    Nat.card {C : Finset (InteractionVec q n) // IsCompleteComponent C ∧ modelRank C = r} *
        numIndepOpTuples q r r =
      numIndepOpTuples q n r := by
  classical
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  let Tup := {s : Fin r → InteractionVec q n // LinearIndependent (ZMod q) s}
  let CC := {C : Finset (InteractionVec q n) // IsCompleteComponent C ∧ modelRank C = r}
  let toCC : Tup → CC := fun s ↦ by
    let C := Finset.univ.filter fun v : InteractionVec q n ↦
      v ∈ Submodule.span (ZMod q) (Set.range s.1) ∧ v ≠ 0
    let I := Finset.univ.image s.1
    have hIcard : I.card = r := by
      rw [Finset.card_image_of_injective _ s.2.injective, Finset.card_fin]
    have hIspan_set : Submodule.span (ZMod q) (I : Set (InteractionVec q n)) =
        Submodule.span (ZMod q) (Set.range s.1) := by congr 1; ext v; simp [I]
    have hIC : I ⊆ C := fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Submodule.subset_span ⟨j, rfl⟩, linearIndependent_apply_ne_zero s.2 j⟩
    have hIind : IsIndependentOpSet I := isIndependentOpSet_of_linearIndependent s.2
    have hCspan : (C : Set (InteractionVec q n)) =
        {v | v ∈ Submodule.span (ZMod q) (I : Set (InteractionVec q n)) ∧ v ≠ 0} := by
      ext v; simp [C, hIspan_set]
    have hCcomp : IsCompleteComponent C := (IsCompleteComponent_def C).mpr ⟨I, hIC, hIind, hCspan⟩
    have hmax := IsCompleteComponent.maximal_isIndependentOpSet hq hCcomp hIC hIind
      (fun μ hμ hμI hind ↦ by
        have hle := card_le_card_of_isIndependentOpSet_le_span hq hind (B := I) (fun v hv ↦ by
          rcases Finset.mem_insert.mp hv with hv_eq | hvI
          · rw [hv_eq]; have hvC : μ ∈ (C : Set _) := hμ; rw [hCspan] at hvC; exact hvC.1
          · exact Submodule.subset_span hvI)
        rw [Finset.card_insert_of_notMem hμI] at hle; omega)
    exact ⟨C, hCcomp, by rw [← hmax.1, hIcard]⟩
  have hfiber : ∀ C : CC, Nat.card {s : Tup // toCC s = C} = numIndepOpTuples q r r := fun C ↦ by
    rcases C with ⟨C, hC, hrC⟩
    let φL := ccBasisEquiv hq hC
    have hs_in : ∀ (s : Tup), toCC s = ⟨C, hC, hrC⟩ → ∀ j,
        s.1 j ∈ Submodule.span (ZMod q) (C : Set (InteractionVec q n)) := fun s hs j ↦ by
      have hj0 : s.1 j ∈ (toCC s).1 := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Submodule.subset_span ⟨j, rfl⟩,
          linearIndependent_apply_ne_zero s.2 j⟩
      exact Submodule.subset_span ((congrArg (fun x : CC ↦ s.1 j ∈ x.1) hs).mp hj0)
    let eqv : {s : Tup // toCC s = ⟨C, hC, hrC⟩} ≃
        {u : Fin r → InteractionVec q r // LinearIndependent (ZMod q) u} :=
      { toFun := fun ⟨s, hs⟩ ↦
          let u : Fin r → InteractionVec q r :=
            fun j ↦ φL.symm ⟨s.1 j, hs_in s hs j⟩ ∘ Fin.cast hrC.symm
          have hu_li : LinearIndependent (ZMod q) u := by
            rw [Fintype.linearIndependent_iff]
            intro c hc j
            have h0 : ∑ k : Fin r, c k • φL.symm ⟨s.1 k, hs_in s hs k⟩ = 0 := by
              ext t
              simpa [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
                congrFun hc (Fin.cast hrC t)
            have h0s : ∑ k : Fin r, c k • s.1 k = 0 := by
              have hφ := congrArg (fun x ↦ (φL x).1) h0
              rw [map_zero, ZeroMemClass.coe_zero] at hφ
              simpa [map_sum, map_smul] using hφ
            exact Fintype.linearIndependent_iff.mp s.2 c h0s j
          ⟨u, hu_li⟩
        invFun := fun u ↦
          let s : Fin r → InteractionVec q n :=
            fun j ↦ (φL (u.1 j ∘ Fin.cast hrC)).1
          have hs_li : LinearIndependent (ZMod q) s := by
            rw [Fintype.linearIndependent_iff]
            intro c hc j
            have h0 : ∑ k : Fin r, c k • (u.1 k ∘ Fin.cast hrC) = 0 := by
              apply φL.injective; ext : 1; simpa [s, map_sum, map_smul] using hc
            have h0u : ∑ k : Fin r, c k • u.1 k = 0 := by
              ext t
              simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
                congrFun h0 (Fin.cast hrC.symm t)
            exact Fintype.linearIndependent_iff.mp u.2 c h0u j
          have hspan_eq : Submodule.span (ZMod q) (Set.range s) =
              Submodule.span (ZMod q) (C : Set (InteractionVec q n)) := by
            let s' : Fin (modelRank C) → InteractionVec q n := fun i ↦ s (Fin.cast hrC i)
            have hrg : Set.range s = Set.range s' := by
              ext x; constructor
              · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hrC.symm j, by simp [s']⟩
              · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hrC i, rfl⟩
            rw [hrg]
            exact span_eq_of_linearIndependent_sub hq hC
              (hs_li.comp (Fin.cast hrC) (Fin.cast_injective _))
              (fun i ↦ (φL (u.1 (Fin.cast hrC i) ∘ Fin.cast hrC)).2)
          ⟨⟨s, hs_li⟩, Subtype.ext <| by
            ext v
            change (v ∈ Finset.univ.filter fun w ↦
              w ∈ Submodule.span (ZMod q) (Set.range s) ∧ w ≠ 0) ↔ v ∈ C
            rw [Finset.mem_filter, hspan_eq, ← mem_completeComponent_iff_mem_span_ne_zero hC]
            simp⟩
        left_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun j ↦ by
          dsimp only
          have hcomp_id :
              ((φL.symm ⟨s.1 j, hs_in s hs j⟩ ∘ Fin.cast hrC.symm) ∘ Fin.cast hrC) =
                φL.symm ⟨s.1 j, hs_in s hs j⟩ := by ext x; simp
          rw [hcomp_id]
          exact congrArg Subtype.val (φL.apply_symm_apply _)
        right_inv := fun u ↦ Subtype.ext <| funext fun j ↦ funext fun t ↦ by
          dsimp only
          rw [φL.symm_apply_apply]; simp }
    rw [Nat.card_congr eqv, card_linearIndependent_eq_numIndepOpTuples]
  rw [← card_linearIndependent_eq_numIndepOpTuples q n r]
  exact card_fiber_const_mul toCC (numIndepOpTuples q r r) hfiber

private lemma dvd_prod_range_of_prime {p n r : ℕ} (hp : Nat.Prime p) :
    (∏ i ∈ Finset.range r, (p ^ r - p ^ i)) ∣
      (∏ i ∈ Finset.range r, (p ^ n - p ^ i)) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hmul := card_completeComponent_mul (q := p) (n := n) (r := r) hp.two_le
  rw [numIndepOpTuples_prime hp, numIndepOpTuples_prime hp] at hmul
  exact ⟨Nat.card {C : Finset (InteractionVec p n) // IsCompleteComponent C ∧ modelRank C = r},
    by rw [← hmul, mul_comm]⟩

/-- Exact counting theorem for rank-$r$ complete components in an $n$-spin $q$-state system
(`app:ppty:NbMCM:inClass` / Eq. `(906)` with corrected exponent $(m_k - 1)r(n - r)$). -/
theorem card_completeComponent_eq {q n r : ℕ} [NeZero q] (hq : 2 ≤ q) :
    Nat.card {C : Finset (InteractionVec q n) // IsCompleteComponent C ∧ modelRank C = r} *
        numIndepOpTuples q r r =
      numIndepOpTuples q n r ∧
      Nat.card {C : Finset (InteractionVec q n) // IsCompleteComponent C ∧ modelRank C = r} =
        numCCFormula q n r := by
  by_cases hr : r ≤ n
  · have hmul := card_completeComponent_mul (n := n) (r := r) hq
    have hformula_mul : numCCFormula q n r * numIndepOpTuples q r r = numIndepOpTuples q n r := by
      rw [numCCFormula_def, numIndepOpTuples_def, numIndepOpTuples_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hdvd := dvd_prod_range_of_prime (n := n) (r := r) (Nat.prime_of_mem_primeFactors hp)
      have hpow : (q.factorization p - 1) * r * (n - r) + (q.factorization p - 1) * r * r =
          (q.factorization p - 1) * n * r := by
        calc (q.factorization p - 1) * r * (n - r) + (q.factorization p - 1) * r * r
            = (q.factorization p - 1) * r * ((n - r) + r) := by ring
          _ = (q.factorization p - 1) * r * n := by rw [Nat.sub_add_cancel hr]
          _ = (q.factorization p - 1) * n * r := by ring
      calc (p ^ ((q.factorization p - 1) * r * (n - r)) *
              ((∏ i ∈ Finset.range r, (p ^ n - p ^ i)) /
                (∏ i ∈ Finset.range r, (p ^ r - p ^ i)))) *
            (p ^ ((q.factorization p - 1) * r * r) * ∏ i ∈ Finset.range r, (p ^ r - p ^ i))
          = (p ^ ((q.factorization p - 1) * r * (n - r)) *
              p ^ ((q.factorization p - 1) * r * r)) *
            (((∏ i ∈ Finset.range r, (p ^ n - p ^ i)) /
                (∏ i ∈ Finset.range r, (p ^ r - p ^ i))) *
              (∏ i ∈ Finset.range r, (p ^ r - p ^ i))) := by ring
        _ = p ^ ((q.factorization p - 1) * n * r) *
              ∏ i ∈ Finset.range r, (p ^ n - p ^ i) := by
            rw [← pow_add, hpow, Nat.div_mul_cancel hdvd]
    exact ⟨hmul, Nat.eq_of_mul_eq_mul_right (numIndepOpTuples_self_pos q r)
      (hmul.trans hformula_mul.symm)⟩
  · have hlt : n < r := Nat.lt_of_not_le hr
    have _ : IsEmpty
        {C : Finset (InteractionVec q n) // IsCompleteComponent C ∧ modelRank C = r} :=
      ⟨fun C ↦ by have := modelRank_le_n hq C.1; omega⟩
    have hcard0 : Nat.card
        {C : Finset (InteractionVec q n) // IsCompleteComponent C ∧ modelRank C = r} = 0 :=
      Nat.card_of_isEmpty
    have hnum0 : numIndepOpTuples q n r = 0 := numIndepOpTuples_eq_zero_of_lt hq hlt
    have hform0 : numCCFormula q n r = 0 := by
      rw [numCCFormula_def]
      have hne : q.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hq
      rcases hne with ⟨p, hp⟩
      refine Finset.prod_eq_zero hp ?_
      have h0 : ∏ i ∈ Finset.range r, (p ^ n - p ^ i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (Nat.sub_self _)
      rw [h0, Nat.zero_div, mul_zero]
    exact ⟨by rw [hcard0, zero_mul, hnum0], hcard0.trans hform0.symm⟩

/-- Counterexample witnessing Erratum #5 in Appendix D.3 Eq. `(906)`:
for $q = 4, n = 2, r = 1$, there are `6` complete components of rank $1$, matching
`numCCFormula 4 2 1 = 6`, whereas the paper's printed formula with exponent
$(m_k - 1)(n^2 - r^2)$ evaluates to `24`. -/
theorem numCC_paper_counterexample :
    Nat.card {C : Finset (InteractionVec 4 2) // IsCompleteComponent C ∧ modelRank C = 1} = 6 ∧
      numCCFormula 4 2 1 = 6 ∧
      (∏ p ∈ (4 : ℕ).primeFactors,
        p ^ (((4 : ℕ).factorization p - 1) * (2 ^ 2 - 1 ^ 2)) *
          ((∏ i ∈ Finset.range 1, (p ^ 2 - p ^ i)) /
            (∏ i ∈ Finset.range 1, (p ^ 1 - p ^ i)))) = 24 ∧
      (6 : ℕ) ≠ 24 := by
  have hpf : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_pow _ (by decide),
      Nat.prime_two.primeFactors]
  have hfac : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same]
  have hform : numCCFormula 4 2 1 = 6 := by
    rw [numCCFormula_def, hpf, Finset.prod_singleton, hfac]; norm_num
  have hcard : Nat.card
      {C : Finset (InteractionVec 4 2) // IsCompleteComponent C ∧ modelRank C = 1} = 6 := by
    rw [(card_completeComponent_eq (q := 4) (n := 2) (r := 1) (by decide)).2, hform]
  have hpaper : (∏ p ∈ (4 : ℕ).primeFactors,
      p ^ (((4 : ℕ).factorization p - 1) * (2 ^ 2 - 1 ^ 2)) *
        ((∏ i ∈ Finset.range 1, (p ^ 2 - p ^ i)) /
          (∏ i ∈ Finset.range 1, (p ^ 1 - p ^ i)))) = 24 := by
    rw [hpf, Finset.prod_singleton, hfac]; norm_num
  exact ⟨hcard, hform, hpaper, by decide⟩

/-- Exact formula `numMCMInClass q n m` (`ppty:NbMCM:inClass`, Eq. `eq:Nb_MCM:inClass`) for the
number of MCMs in the equivalence class with rank multiplicities $\{m_k\}_{1 \le k \le n}$:
$\mathcal{N}_{\mathrm{MCM}} =
\mathcal{N}_q(n, r) / \prod_{k=1}^n \bigl(m_k!\,\mathcal{N}_q(k, k)^{m_k}\bigr)$
where $r = \sum_{k=1}^n k\,m_k$. -/
def numMCMInClass (q n : ℕ) (m : ℕ → ℕ) : ℕ :=
  numIndepOpTuples q n (∑ k ∈ Finset.Icc 1 n, k * m k) /
    ∏ k ∈ Finset.Icc 1 n, (numIndepOpTuples q k k) ^ (m k) * (m k)!

theorem numMCMInClass_def (q n : ℕ) (m : ℕ → ℕ) :
    numMCMInClass q n m =
      numIndepOpTuples q n (∑ k ∈ Finset.Icc 1 n, k * m k) /
        ∏ k ∈ Finset.Icc 1 n, (numIndepOpTuples q k k) ^ (m k) * (m k)! := by
  rfl

private lemma isMCMPartition_sum_eq_zero {q n : ℕ} (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))} (hp : IsMCMPartition parts)
    (w : parts → InteractionVec q n)
    (hw : ∀ C : parts, w C ∈ Submodule.span (ZMod q) (C.1 : Set (InteractionVec q n)))
    (hsum : ∑ C : parts, w C = 0) : ∀ C : parts, w C = 0 := by
  classical
  have hp' := (IsMCMPartition_def parts).mp hp
  rcases (IsIndependentComponents_def parts).mp hp'.2 with ⟨B, hB⟩
  have hB' := (IsIndependentWithBases_def parts B).mp hB
  intro C₀
  by_contra hw0
  have hsplit : w C₀ = -(∑ C ∈ (Finset.univ : Finset parts).erase C₀, w C) :=
    eq_neg_of_add_eq_zero_left
      ((Finset.add_sum_erase Finset.univ w (Finset.mem_univ C₀)).trans hsum)
  have hspan_C : ∀ C : parts, Submodule.span (ZMod q) (C.1 : Set (InteractionVec q n)) =
      Submodule.span (ZMod q) (B C.1 : Set (InteractionVec q n)) := fun C ↦
    (IsCompleteComponent.span_basis_eq_and_subset hq (hp'.1 C.1 C.2).2 (hB'.2.1 C.1 C.2)).1.symm
  have hin : w C₀ ∈ Submodule.span (ZMod q) (B C₀.1 : Set (InteractionVec q n)) :=
    hspan_C C₀ ▸ hw C₀
  have hout : w C₀ ∈ Submodule.span (ZMod q)
      (⋃ C' ∈ parts.erase C₀.1, (B C' : Set (InteractionVec q n))) := by
    rw [hsplit]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun C hC ↦ ?_)
    have hCne : C.1 ≠ C₀.1 := fun h ↦ (Finset.mem_erase.mp hC).1 (Subtype.ext h)
    exact Submodule.span_mono (fun x hx ↦ Set.mem_iUnion₂.mpr
      ⟨C.1, Finset.mem_erase.mpr ⟨hCne, C.2⟩, hx⟩) (hspan_C C ▸ hw C)
  exact hB'.2.2 C₀.1 C₀.2 (w C₀) hin hw0 hout

/-- Exact counting theorem for MCMs within a gauge-equivalence class (`ppty:NbMCM:inClass`,
Eq. `eq:Nb_MCM:inClass`): the number of $n$-spin $q$-state MCMs whose ICC rank multiplicities
equal $m_k$ ($1 \le k \le n$) is
$\mathcal{N}_q(n, r) / \prod_{k=1}^n (m_k!\,\mathcal{N}_q(k, k)^{m_k})$
with $r = \sum_{k=1}^n k\,m_k$. -/
theorem card_mcmInClass_eq {q n : ℕ} [NeZero q] (hq : 2 ≤ q) (m : ℕ → ℕ)
    (hm_supp : ∀ k, k ∉ Finset.Icc 1 n → m k = 0) :
    Nat.card {M : Finset (InteractionVec q n) //
        ∃ parts : Finset (Finset (InteractionVec q n)),
          IsMCMPartition parts ∧ parts.biUnion id = M ∧ ∀ k, mcmRankMult parts k = m k} *
        (∏ k ∈ Finset.Icc 1 n, (numIndepOpTuples q k k) ^ (m k) * (m k)!) =
      numIndepOpTuples q n (∑ k ∈ Finset.Icc 1 n, k * m k) ∧
      Nat.card {M : Finset (InteractionVec q n) //
          ∃ parts : Finset (Finset (InteractionVec q n)),
            IsMCMPartition parts ∧ parts.biUnion id = M ∧ ∀ k, mcmRankMult parts k = m k} =
        numMCMInClass q n m := by
  classical
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  let r := ∑ k ∈ Finset.Icc 1 n, k * m k
  let denom := ∏ k ∈ Finset.Icc 1 n, (numIndepOpTuples q k k) ^ (m k) * (m k)!
  let Cls := {M : Finset (InteractionVec q n) //
    ∃ parts : Finset (Finset (InteractionVec q n)),
      IsMCMPartition parts ∧ parts.biUnion id = M ∧ ∀ k, mcmRankMult parts k = m k}
  by_cases hr : r ≤ n
  · have hdenom_pos : 0 < denom := Finset.prod_pos fun k _ ↦ mul_pos
      (pow_pos (numIndepOpTuples_self_pos q k) _) (Nat.factorial_pos _)
    let Slot := (k : Finset.Icc 1 n) × Fin (m k.1)
    let Index := (s : Slot) × Fin s.1.1
    have hcard_idx : Fintype.card Index = r := by
      dsimp only [Index, Slot]
      rw [Fintype.card_sigma]
      simp_rw [Fintype.card_fin]
      rw [Fintype.sum_sigma]
      calc ∑ k : Finset.Icc 1 n, ∑ _ : Fin (m k.1), k.1
          = ∑ k : Finset.Icc 1 n, m k.1 * k.1 := by simp [Finset.sum_const, smul_eq_mul]
        _ = r := by
            rw [Finset.sum_coe_sort (Finset.Icc 1 n) fun k ↦ m k * k]
            exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    let eIdx : Index ≃ Fin r := Fintype.equivFinOfCardEq hcard_idx
    let Tup := {v : Index → InteractionVec q n // LinearIndependent (ZMod q) v}
    have hTup_eq : Nat.card Tup = numIndepOpTuples q n r := card_linearIndependent_of_equiv eIdx
    let compOfSlot : Tup → Slot → Finset (InteractionVec q n) := fun v s ↦
      Finset.univ.filter fun w : InteractionVec q n ↦
        w ∈ Submodule.span (ZMod q) (Set.range fun j : Fin s.1.1 ↦ v.1 ⟨s, j⟩) ∧ w ≠ 0
    have hSlot_comp : ∀ (v : Tup) (s : Slot),
        (compOfSlot v s).Nonempty ∧ IsCompleteComponent (compOfSlot v s) ∧
          modelRank (compOfSlot v s) = s.1.1 := fun v s ↦ by
      let B_s := Finset.univ.image fun j : Fin s.1.1 ↦ v.1 ⟨s, j⟩
      have hinj_j : Function.Injective (fun j : Fin s.1.1 ↦ v.1 ⟨s, j⟩) := fun j₁ j₂ h ↦
        eq_of_heq (Sigma.ext_iff.mp (v.2.injective h)).2
      have hspan_B : Submodule.span (ZMod q) (B_s : Set (InteractionVec q n)) =
          Submodule.span (ZMod q) (Set.range fun j : Fin s.1.1 ↦ v.1 ⟨s, j⟩) := by
        congr 1; ext w; simp [B_s]
      have hBs_sub : B_s ⊆ compOfSlot v s := fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.subset_span ⟨j, rfl⟩,
          linearIndependent_apply_ne_zero v.2 ⟨s, j⟩⟩
      have hBs_ind : IsIndependentOpSet B_s :=
        isIndependentOpSet_of_linearIndependent (v.2.comp (fun j ↦ ⟨s, j⟩)
          fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2)
      have hC_eq : (compOfSlot v s : Set (InteractionVec q n)) =
          {w | w ∈ Submodule.span (ZMod q) (B_s : Set (InteractionVec q n)) ∧ w ≠ 0} := by
        ext w; simp [compOfSlot, hspan_B]
      have hcomp : IsCompleteComponent (compOfSlot v s) :=
        (IsCompleteComponent_def _).mpr ⟨B_s, hBs_sub, hBs_ind, hC_eq⟩
      have hmax := IsCompleteComponent.maximal_isIndependentOpSet hq hcomp hBs_sub hBs_ind
        (fun μ hμ hμB hind ↦ by
          have hle := card_le_card_of_isIndependentOpSet_le_span hq hind (B := B_s) (fun w hw ↦ by
            rcases Finset.mem_insert.mp hw with hw_eq | hwB
            · rw [hw_eq]; have hwC : μ ∈ (compOfSlot v s : Set _) := hμ
              rw [hC_eq] at hwC; exact hwC.1
            · exact Submodule.subset_span hwB)
          rw [Finset.card_insert_of_notMem hμB] at hle; omega)
      exact ⟨⟨v.1 ⟨s, ⟨0, (Finset.mem_Icc.mp s.1.2).1⟩⟩,
          hBs_sub (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩,
        hcomp, by rw [← hmax.1, Finset.card_image_of_injective _ hinj_j, Finset.card_fin]⟩
    have hSlot_disj : ∀ (v : Tup) {s₁ s₂ : Slot}, s₁ ≠ s₂ →
        Disjoint (compOfSlot v s₁) (compOfSlot v s₂) := fun v {s₁ s₂} hne ↦ by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hw₁' := (Finset.mem_filter.mp hw₁).2
      have hw₂' := (Finset.mem_filter.mp hw₂).2
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw₁' hw₂'
      rcases hw₁'.1 with ⟨c₁, hc₁⟩; rcases hw₂'.1 with ⟨c₂, hc₂⟩
      let c : Index → ZMod q := fun ⟨s, j⟩ ↦
        if hs1 : s = s₁ then c₁ ⟨j.1, by rw [← hs1]; exact j.2⟩
        else if hs2 : s = s₂ then -c₂ ⟨j.1, by rw [← hs2]; exact j.2⟩ else 0
      have hsum0 : ∑ p : Index, c p • v.1 p = 0 := by
        rw [Fintype.sum_sigma (fun p : Index ↦ c p • v.1 p),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ s₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ s₂⟩)]
        have hrest : ∑ s ∈ ((Finset.univ : Finset Slot).erase s₁).erase s₂,
            ∑ j : Fin s.1.1, c ⟨s, j⟩ • v.1 ⟨s, j⟩ = 0 :=
          Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun j _ ↦ by
            simp [c, (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1, (Finset.mem_erase.mp hs).1]
        have hs1_sum : ∑ j : Fin s₁.1.1, c ⟨s₁, j⟩ • v.1 ⟨s₁, j⟩ = w := by
          rw [← hc₁, Finsupp.sum_fintype c₁ (fun j r ↦ r • v.1 ⟨s₁, j⟩) (fun _ ↦ zero_smul _ _)]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [c]
        have hs2_sum : ∑ j : Fin s₂.1.1, c ⟨s₂, j⟩ • v.1 ⟨s₂, j⟩ = -w := by
          rw [← hc₂, Finsupp.sum_fintype c₂ (fun j r ↦ r • v.1 ⟨s₂, j⟩) (fun _ ↦ zero_smul _ _),
            ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [c, hne.symm, neg_smul]
        rw [hrest, add_zero, hs1_sum, hs2_sum, add_neg_cancel]
      have hc0 := Fintype.linearIndependent_iff.mp v.2 c hsum0
      apply hw₁'.2
      rw [← hc₁, Finsupp.sum_fintype c₁ (fun j r ↦ r • v.1 ⟨s₁, j⟩) (fun _ ↦ zero_smul _ _)]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hj0 := hc0 ⟨s₁, j⟩; simp only [c, ↓reduceDIte] at hj0; rw [hj0, zero_smul]
    have hSlot_inj : ∀ v : Tup, Function.Injective (compOfSlot v) := fun v s₁ s₂ heq ↦ by
      by_contra hne
      rcases (hSlot_comp v s₁).1 with ⟨w, hw⟩
      exact Finset.disjoint_left.mp (hSlot_disj v hne) hw (heq ▸ hw)
    let partsOf : Tup → Finset (Finset (InteractionVec q n)) := fun v ↦
      Finset.univ.image (compOfSlot v)
    have hpartsOf_spec : ∀ v : Tup, IsMCMPartition (partsOf v) ∧
        ∀ k, mcmRankMult (partsOf v) k = m k := fun v ↦ by
      have hcomp : ∀ C ∈ partsOf v, C.Nonempty ∧ IsCompleteComponent C := fun C hC ↦ by
        rcases Finset.mem_image.mp hC with ⟨s, _, rfl⟩
        exact ⟨(hSlot_comp v s).1, (hSlot_comp v s).2.1⟩
      let B : Finset (InteractionVec q n) → Finset (InteractionVec q n) := fun C ↦
        if hC : C ∈ partsOf v then
          Finset.univ.image fun j : Fin (Classical.choose (Finset.mem_image.mp hC)).1.1 ↦
            v.1 ⟨Classical.choose (Finset.mem_image.mp hC), j⟩
        else ∅
      have hB_eq : ∀ s : Slot, B (compOfSlot v s) = Finset.univ.image
          fun j : Fin s.1.1 ↦ v.1 ⟨s, j⟩ := fun s ↦ by
        have hmem : compOfSlot v s ∈ partsOf v := Finset.mem_image_of_mem _ (Finset.mem_univ s)
        dsimp only [B]
        rw [dite_eq_left_of_eq_true (eq_true hmem)]
        have hs' : Classical.choose (Finset.mem_image.mp hmem) = s :=
          hSlot_inj v (Classical.choose_spec (Finset.mem_image.mp hmem)).2
        exact congrArg (fun x : Slot ↦ Finset.univ.image fun j : Fin x.1.1 ↦ v.1 ⟨x, j⟩) hs'
      have hdisj : (partsOf v : Set (Finset (InteractionVec q n))).Pairwise Disjoint := by
        intro C₁ hC₁ C₂ hC₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁) with ⟨s₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨s₂, _, rfl⟩
        exact hSlot_disj v fun h ↦ hne (congrArg (compOfSlot v) h)
      have hbasis : ∀ C ∈ partsOf v, IsComponentBasis C (B C) := fun C hC ↦ by
        rcases Finset.mem_image.mp hC with ⟨s, _, rfl⟩
        rw [hB_eq s, IsComponentBasis_def]
        refine ⟨isIndependentOpSet_of_linearIndependent (v.2.comp (fun j ↦ ⟨s, j⟩)
            fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2), ?_, ?_⟩
        · intro w hw
          have hw' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2.1
          have hsp : Submodule.span (ZMod q) (Set.range fun j : Fin s.1.1 ↦ v.1 ⟨s, j⟩) =
              Submodule.span (ZMod q) ((Finset.univ.image
                fun j : Fin s.1.1 ↦ v.1 ⟨s, j⟩ : Finset _) : Set _) := by
            congr 1; ext x; simp
          rw [hsp] at hw'; exact hw'
        · have hinj_j : Function.Injective (fun j : Fin s.1.1 ↦ v.1 ⟨s, j⟩) := fun j₁ j₂ h ↦
            eq_of_heq (Sigma.ext_iff.mp (v.2.injective h)).2
          rw [Finset.card_image_of_injective _ hinj_j, Finset.card_fin,
            IsCompleteComponent.modelDim_eq_modelRank hq (hSlot_comp v s).2.1,
            (hSlot_comp v s).2.2]
      have hli : LinearIndependent (ZMod q)
          (fun p : (C : partsOf v) × (B C.1) ↦ (p.2 : InteractionVec q n)) := by
        let eP : (C : partsOf v) × (B C.1) ≃ Index :=
          { toFun := fun ⟨⟨C, hC⟩, ⟨w, hw⟩⟩ ↦
              let s := Classical.choose (Finset.mem_image.mp hC)
              have hs : compOfSlot v s = C := (Classical.choose_spec (Finset.mem_image.mp hC)).2
              have hp2 : w ∈ Finset.univ.image fun j : Fin s.1.1 ↦ v.1 ⟨s, j⟩ := by
                have h : w ∈ B C := hw; rw [← hs, hB_eq s] at h; exact h
              ⟨s, Classical.choose (Finset.mem_image.mp hp2)⟩
            invFun := fun ⟨s, j⟩ ↦
              ⟨⟨compOfSlot v s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩,
                ⟨v.1 ⟨s, j⟩, by rw [hB_eq s]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩⟩
            left_inv := fun ⟨⟨C, hC⟩, ⟨w, hw⟩⟩ ↦ by
              dsimp only
              set s := Classical.choose (Finset.mem_image.mp hC)
              have hs : compOfSlot v s = C := (Classical.choose_spec (Finset.mem_image.mp hC)).2
              have hw' : w ∈ Finset.univ.image fun j : Fin s.1.1 ↦ v.1 ⟨s, j⟩ := by
                have h : w ∈ B C := hw; rw [← hs, hB_eq s] at h; exact h
              have hw_eq : v.1 ⟨s, Classical.choose (Finset.mem_image.mp hw')⟩ = w :=
                (Classical.choose_spec (Finset.mem_image.mp hw')).2
              refine Sigma.ext (Subtype.ext hs) ?_
              exact (Subtype.heq_iff_coe_eq (fun x ↦ by dsimp only; rw [hs])).mpr hw_eq
            right_inv := fun ⟨s, j⟩ ↦ by
              dsimp only
              have hs_mem : compOfSlot v s ∈ partsOf v :=
                Finset.mem_image_of_mem _ (Finset.mem_univ s)
              have hs_spec := (Classical.choose_spec (Finset.mem_image.mp hs_mem)).2
              set s' := Classical.choose (Finset.mem_image.mp hs_mem)
              have hp2 : v.1 ⟨s, j⟩ ∈ Finset.univ.image fun j' : Fin s'.1.1 ↦ v.1 ⟨s', j'⟩ := by
                have h : v.1 ⟨s, j⟩ ∈ B (compOfSlot v s) := by
                  rw [hB_eq s]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
                rw [← hs_spec, hB_eq s'] at h; exact h
              have hj_spec : v.1 ⟨s', Classical.choose (Finset.mem_image.mp hp2)⟩ = v.1 ⟨s, j⟩ :=
                (Classical.choose_spec (Finset.mem_image.mp hp2)).2
              exact v.2.injective hj_spec }
        have hfun : (fun p : (C : partsOf v) × (B C.1) ↦ (p.2 : InteractionVec q n)) =
            v.1 ∘ eP := funext fun ⟨⟨C, hC⟩, ⟨w, hw⟩⟩ ↦ by
          dsimp only [Function.comp_apply, eP]
          set s := Classical.choose (Finset.mem_image.mp hC)
          have hs : compOfSlot v s = C := (Classical.choose_spec (Finset.mem_image.mp hC)).2
          have hp2 : w ∈ Finset.univ.image fun j : Fin s.1.1 ↦ v.1 ⟨s, j⟩ := by
            have h : w ∈ B C := hw; rw [← hs, hB_eq s] at h; exact h
          exact (Classical.choose_spec (Finset.mem_image.mp hp2)).2.symm
        rw [hfun]
        exact v.2.comp eP eP.injective
      refine ⟨(IsMCMPartition_def _).mpr ⟨hcomp,
        (IsIndependentComponents_def _).mpr ⟨B,
          (isIndependentWithBases_iff_linearIndependent_sigma hdisj hbasis).mpr hli⟩⟩, fun k ↦ ?_⟩
      rw [mcmRankMult_def]
      by_cases hk : k ∈ Finset.Icc 1 n
      · refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (m k))))
          (fun C hC ↦ by
            let s := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hC).1)
            have hs := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hC).1)).2
            have hsk : s.1.1 = k := by
              rw [← (hSlot_comp v s).2.2, hs, (Finset.mem_filter.mp hC).2]
            exact Fin.cast (congrArg m hsk) s.2) ?_ ?_ ?_).trans (Finset.card_fin (m k))
        · intro _ _; exact Finset.mem_univ _
        · intro C₁ hC₁ C₂ hC₂ hEq
          set s1 := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1)
          set s2 := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1)
          have hs1 : compOfSlot v s1 = C₁ :=
            (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1)).2
          have hs2 : compOfSlot v s2 = C₂ :=
            (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1)).2
          have hs1k : s1.1.1 = k := by
            rw [← (hSlot_comp v s1).2.2, hs1, (Finset.mem_filter.mp hC₁).2]
          have hs2k : s2.1.1 = k := by
            rw [← (hSlot_comp v s2).2.2, hs2, (Finset.mem_filter.mp hC₂).2]
          have hval : s1.2.1 = s2.2.1 := by
            simpa only [Fin.val_cast] using congrArg Fin.val hEq
          have hs_eq : s1 = s2 := Sigma.ext (Subtype.ext (hs1k.trans hs2k.symm))
            ((Fin.heq_ext_iff (congrArg m (hs1k.trans hs2k.symm))).mpr hval)
          rw [← hs1, ← hs2, hs_eq]
        · intro j _
          let s : Slot := ⟨⟨k, hk⟩, j⟩
          have hmem : compOfSlot v s ∈ partsOf v := Finset.mem_image_of_mem _ (Finset.mem_univ s)
          refine ⟨compOfSlot v s, Finset.mem_filter.mpr ⟨hmem, (hSlot_comp v s).2.2⟩, ?_⟩
          have hs' : Classical.choose (Finset.mem_image.mp hmem) = s :=
            hSlot_inj v (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          refine Fin.ext ?_
          change (Classical.choose (Finset.mem_image.mp hmem)).2.1 = j.1
          rw [hs']
      · rw [hm_supp k hk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro C hC hrk
        rcases Finset.mem_image.mp hC with ⟨s, _, rfl⟩
        rw [(hSlot_comp v s).2.2] at hrk
        exact hk (hrk ▸ s.1.2)
    let toCls : Tup → Cls := fun v ↦
      ⟨(partsOf v).biUnion id, partsOf v, (hpartsOf_spec v).1, rfl, (hpartsOf_spec v).2⟩
    have hcard_fiber : ∀ M : Cls, Nat.card {v : Tup // toCls v = M} = denom := fun M ↦ by
      rcases M with ⟨M, parts, hmcm, hU, hm_parts⟩
      have hmcm' := (IsMCMPartition_def parts).mp hmcm
      let partsK (k : Finset.Icc 1 n) := parts.filter fun C ↦ modelRank C = k.1
      have hpartsK_card : ∀ k : Finset.Icc 1 n, (partsK k).card = m k.1 := fun k ↦ by
        simpa [partsK, mcmRankMult_def] using hm_parts k.1
      let e₀ : ∀ k : Finset.Icc 1 n, Fin (m k.1) ≃ partsK k := fun k ↦
        (Fintype.equivFinOfCardEq (by simp [hpartsK_card k])).symm
      let compOf : (k : Finset.Icc 1 n) → Fin (m k.1) → Finset (InteractionVec q n) :=
        fun k j ↦ (e₀ k j).1
      have hcompOf_mem : ∀ k j, compOf k j ∈ parts := fun k j ↦
        (Finset.mem_filter.mp (e₀ k j).2).1
      have hcompOf_rank : ∀ k j, modelRank (compOf k j) = k.1 := fun k j ↦
        (Finset.mem_filter.mp (e₀ k j).2).2
      let phi0 : ∀ (k : Finset.Icc 1 n) (j : Fin (m k.1)),
          InteractionVec q k.1 ≃ₗ[ZMod q]
            Submodule.span (ZMod q) (compOf k j : Set (InteractionVec q n)) :=
        fun k j ↦
          (LinearEquiv.funCongrLeft (ZMod q) (ZMod q) (finCastEquiv (hcompOf_rank k j))).trans
            (ccBasisEquiv hq (hmcm'.1 _ (hcompOf_mem k j)).2)
      let Target := (k : Finset.Icc 1 n) →
        Equiv.Perm (Fin (m k.1)) ×
          (Fin (m k.1) → {u : Fin k.1 → InteractionVec q k.1 // LinearIndependent (ZMod q) u})
      let slotPermOf : ((k : Finset.Icc 1 n) → Equiv.Perm (Fin (m k.1))) → Slot ≃ parts := fun σ ↦
        { toFun := fun ⟨k, j⟩ ↦ ⟨compOf k (σ k j), hcompOf_mem k (σ k j)⟩
          invFun := fun ⟨C, hC⟩ ↦
            let k : Finset.Icc 1 n := ⟨modelRank C,
              Finset.mem_Icc.mpr ⟨hmcm.rank_pos hq hC, modelRank_le_n hq C⟩⟩
            ⟨k, (σ k).symm ((e₀ k).symm ⟨C, Finset.mem_filter.mpr ⟨hC, rfl⟩⟩)⟩
          left_inv := fun ⟨k, j⟩ ↦ by
            dsimp only
            set C₀ := compOf k (σ k j)
            have hrk : modelRank C₀ = k.1 := hcompOf_rank k (σ k j)
            let k' : Finset.Icc 1 n := ⟨modelRank C₀,
              Finset.mem_Icc.mpr ⟨hmcm.rank_pos hq (hcompOf_mem k _), modelRank_le_n hq _⟩⟩
            have hk_eq : k' = k := Subtype.ext hrk
            refine Sigma.ext hk_eq ?_
            have hval : ((σ k').symm ((e₀ k').symm ⟨C₀,
                Finset.mem_filter.mpr ⟨hcompOf_mem k (σ k j), rfl⟩⟩)).1 = j.1 := by
              have hcast : ∀ (k₁ k₂ : Finset.Icc 1 n) (hk : k₁ = k₂)
                  (hC₁ : C₀ ∈ partsK k₁) (hC₂ : C₀ ∈ partsK k₂),
                  ((σ k₁).symm ((e₀ k₁).symm ⟨C₀, hC₁⟩)).1 =
                    ((σ k₂).symm ((e₀ k₂).symm ⟨C₀, hC₂⟩)).1 := by
                rintro k₁ _ rfl hC₁ hC₂; rfl
              rw [hcast k' k hk_eq _ (Finset.mem_filter.mpr ⟨hcompOf_mem k (σ k j), hrk⟩)]
              have hsub : (⟨C₀, Finset.mem_filter.mpr ⟨hcompOf_mem k (σ k j), hrk⟩⟩ : partsK k) =
                  e₀ k (σ k j) := Subtype.ext rfl
              rw [hsub, (e₀ k).symm_apply_apply, (σ k).symm_apply_apply]
            exact (Fin.heq_ext_iff (congrArg (fun x : Finset.Icc 1 n ↦ m x.1) hk_eq)).mpr hval
          right_inv := fun ⟨C, hC⟩ ↦ Subtype.ext <| by
            dsimp only
            let k : Finset.Icc 1 n := ⟨modelRank C,
              Finset.mem_Icc.mpr ⟨hmcm.rank_pos hq hC, modelRank_le_n hq C⟩⟩
            change ((e₀ k) ((σ k) ((σ k).symm ((e₀ k).symm ⟨C, _⟩)))).1 = C
            rw [(σ k).apply_symm_apply, (e₀ k).apply_symm_apply] }
      let invVFun : Target → Index → InteractionVec q n := fun P ⟨⟨k, j⟩, t⟩ ↦
        (phi0 k ((P k).1 j) (((P k).2 j).1 t)).1
      have hinv_li : ∀ P : Target, LinearIndependent (ZMod q) (invVFun P) := fun P ↦ by
        let slotPerm := slotPermOf (fun k ↦ (P k).1)
        rw [Fintype.linearIndependent_iff]
        intro c hc ⟨s₀, t₀⟩
        let fSlot : Slot → InteractionVec q n := fun s ↦
          ∑ t : Fin s.1.1, c ⟨s, t⟩ • invVFun P ⟨s, t⟩
        let w : parts → InteractionVec q n := fun C ↦ fSlot (slotPerm.symm C)
        have hw_span_slot : ∀ s : Slot, fSlot s ∈
            Submodule.span (ZMod q) ((slotPerm s).1 : Set (InteractionVec q n)) := by
          rintro ⟨k, j⟩
          dsimp only [fSlot, slotPerm, slotPermOf]
          refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ ?_
          exact (phi0 k ((P k).1 j) (((P k).2 j).1 t)).2
        have hw_span : ∀ C : parts, w C ∈
            Submodule.span (ZMod q) (C.1 : Set (InteractionVec q n)) := fun C ↦ by
          have h := hw_span_slot (slotPerm.symm C)
          rwa [slotPerm.apply_symm_apply] at h
        have hw_sum : ∑ C : parts, w C = 0 := by
          rw [← hc, Fintype.sum_sigma (fun p : Index ↦ c p • invVFun P p)]
          exact (Fintype.sum_equiv slotPerm fSlot w
            fun s ↦ by dsimp only [w]; rw [slotPerm.symm_apply_apply]).symm
        have hw0 := isMCMPartition_sum_eq_zero hq hmcm w hw_span hw_sum (slotPerm s₀)
        have hs₀_sum : ∑ t : Fin s₀.1.1, c ⟨s₀, t⟩ • invVFun P ⟨s₀, t⟩ = 0 := by
          dsimp only [w] at hw0
          rwa [slotPerm.symm_apply_apply] at hw0
        rcases s₀ with ⟨k₀, j₀⟩
        have hu0 : ∑ t : Fin k₀.1, c ⟨⟨k₀, j₀⟩, t⟩ • ((P k₀).2 j₀).1 t = 0 := by
          apply (phi0 k₀ ((P k₀).1 j₀)).injective
          ext : 1
          simpa [invVFun, map_sum, map_smul] using hs₀_sum
        exact Fintype.linearIndependent_iff.mp ((P k₀).2 j₀).2 _ hu0 t₀
      have hcomp_slot : ∀ (P : Target) (s : Slot),
          compOfSlot ⟨invVFun P, hinv_li P⟩ s = compOf s.1 ((P s.1).1 s.2) := by
        intro P ⟨k, j⟩
        dsimp only
        let C := compOf k ((P k).1 j)
        have hCcomp : IsCompleteComponent C := (hmcm'.1 C (hcompOf_mem k ((P k).1 j))).2
        let s' : Fin (modelRank C) → InteractionVec q n := fun i ↦
          invVFun P ⟨⟨k, j⟩, Fin.cast (hcompOf_rank k ((P k).1 j)) i⟩
        have hs'_li : LinearIndependent (ZMod q) s' :=
          (hinv_li P).comp (fun i ↦ (⟨⟨k, j⟩, Fin.cast (hcompOf_rank k ((P k).1 j)) i⟩ : Index))
            fun i₁ i₂ h ↦
              Fin.cast_injective (hcompOf_rank k ((P k).1 j)) (eq_of_heq (Sigma.ext_iff.mp h).2)
        have hrg : Set.range (fun t : Fin k.1 ↦ invVFun P ⟨⟨k, j⟩, t⟩) = Set.range s' := by
          ext x; constructor
          · rintro ⟨t, rfl⟩; exact ⟨Fin.cast (hcompOf_rank k ((P k).1 j)).symm t, by simp [s']⟩
          · rintro ⟨i, rfl⟩; exact ⟨Fin.cast (hcompOf_rank k ((P k).1 j)) i, rfl⟩
        have hspan_eq : Submodule.span (ZMod q)
            (Set.range fun t : Fin k.1 ↦ invVFun P ⟨⟨k, j⟩, t⟩) =
            Submodule.span (ZMod q) (C : Set (InteractionVec q n)) := by
          rw [hrg]
          exact span_eq_of_linearIndependent_sub hq hCcomp hs'_li
            fun i ↦ (phi0 k ((P k).1 j) (((P k).2 j).1 _)).2
        ext x
        change (x ∈ Finset.univ.filter fun w ↦
          w ∈ Submodule.span (ZMod q) (Set.range fun t : Fin k.1 ↦ invVFun P ⟨⟨k, j⟩, t⟩) ∧
            w ≠ 0) ↔ x ∈ C
        rw [Finset.mem_filter, hspan_eq, ← mem_completeComponent_iff_mem_span_ne_zero hCcomp]
        simp
      let toTargetFn : ∀ v : Tup, (partsOf v = parts) → Target := fun v hv_parts k ↦
        let f : Fin (m k.1) → Fin (m k.1) := fun j ↦
          (e₀ k).symm ⟨compOfSlot v ⟨k, j⟩, Finset.mem_filter.mpr
            ⟨hv_parts ▸ Finset.mem_image_of_mem (compOfSlot v) (Finset.mem_univ (⟨k, j⟩ : Slot)),
              (hSlot_comp v ⟨k, j⟩).2.2⟩⟩
        have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ eq_of_heq (Sigma.ext_iff.mp
          (hSlot_inj v (congrArg (fun x : partsK k ↦ x.1) ((e₀ k).symm.injective h)))).2
        let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        have hC_eq : ∀ j, compOf k (σ j) = compOfSlot v ⟨k, j⟩ := fun j ↦ by
          change ((e₀ k) ((e₀ k).symm ⟨compOfSlot v ⟨k, j⟩, _⟩)).1 = _
          rw [(e₀ k).apply_symm_apply]
        let u : Fin (m k.1) →
            {u : Fin k.1 → InteractionVec q k.1 // LinearIndependent (ZMod q) u} := fun j ↦
          have hs_in : ∀ t : Fin k.1, v.1 ⟨⟨k, j⟩, t⟩ ∈
              Submodule.span (ZMod q) (compOf k (σ j) : Set (InteractionVec q n)) :=
            fun t ↦ Submodule.subset_span (by
              rw [hC_eq j]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Submodule.subset_span ⟨t, rfl⟩, linearIndependent_apply_ne_zero v.2 ⟨⟨k, j⟩, t⟩⟩)
          ⟨fun t ↦ (phi0 k (σ j)).symm ⟨v.1 ⟨⟨k, j⟩, t⟩, hs_in t⟩, by
            rw [Fintype.linearIndependent_iff]
            intro c hc t
            have h0 : ∑ x : Fin k.1, c x • v.1 ⟨⟨k, j⟩, x⟩ = 0 := by
              have hφ := congrArg (fun z ↦ (phi0 k (σ j) z).1) hc
              rw [map_zero, ZeroMemClass.coe_zero] at hφ
              simpa [map_sum, map_smul] using hφ
            have hzero := Fintype.linearIndependent_iff.mp v.2
              (fun p ↦ if hp : p.1 = ⟨k, j⟩ then
                c (Fin.cast (congrArg (fun s : Slot ↦ s.1.1) hp) p.2) else 0) (by
                rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨k, j⟩ : Slot)
                  (fun s _ hs ↦ by simp [hs]) (fun h ↦ absurd (Finset.mem_univ _) h)]
                simpa using h0) ⟨⟨k, j⟩, t⟩
            simpa using hzero⟩
        (σ, u)
      let eqv : {v : Tup // toCls v = ⟨M, parts, hmcm, hU, hm_parts⟩} ≃ Target :=
        { toFun := fun ⟨v, hv⟩ ↦
            toTargetFn v (IsMCMPartition.unique hq (hpartsOf_spec v).1 hmcm
              (by simpa [toCls, hU] using congrArg Subtype.val hv))
          invFun := fun P ↦
            let slotPerm := slotPermOf (fun k ↦ (P k).1)
            have hparts_eq : partsOf ⟨invVFun P, hinv_li P⟩ = parts := by
              ext C; simp only [partsOf, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨s, rfl⟩; rw [hcomp_slot P s]; exact hcompOf_mem s.1 ((P s.1).1 s.2)
              · intro hC
                exact ⟨slotPerm.symm ⟨C, hC⟩, by
                  rw [hcomp_slot P]
                  exact congrArg Subtype.val (slotPerm.apply_symm_apply ⟨C, hC⟩)⟩
            ⟨⟨invVFun P, hinv_li P⟩,
              Subtype.ext <| by change (partsOf _).biUnion id = M; rw [hparts_eq, hU]⟩
          left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun ⟨⟨k, j⟩, t⟩ ↦ by
            dsimp [toTargetFn, invVFun]
            exact congrArg Subtype.val ((phi0 k _).apply_symm_apply _)
          right_inv := fun P ↦ funext fun k ↦ by
            dsimp only [toTargetFn]
            have hsymm : ∀ {j₁ j₂ : Fin (m k.1)} (h : j₁ = j₂) (x : InteractionVec q k.1)
                (hx : (phi0 k j₂ x).1 ∈
                  Submodule.span (ZMod q) (compOf k j₁ : Set (InteractionVec q n))),
                (phi0 k j₁).symm ⟨(phi0 k j₂ x).1, hx⟩ = x := by
              rintro _ _ rfl _ _; exact (phi0 k _).symm_apply_apply _
            have hσ : ∀ (j : Fin (m k.1))
                (hm_j : compOfSlot ⟨invVFun P, hinv_li P⟩ ⟨k, j⟩ ∈ partsK k),
                (e₀ k).symm ⟨compOfSlot ⟨invVFun P, hinv_li P⟩ ⟨k, j⟩, hm_j⟩ = (P k).1 j :=
              fun j hm_j ↦ by
                have hsub : (⟨compOfSlot ⟨invVFun P, hinv_li P⟩ ⟨k, j⟩, hm_j⟩ : partsK k) =
                    e₀ k ((P k).1 j) := Subtype.ext (hcomp_slot P ⟨k, j⟩)
                rw [hsub, (e₀ k).symm_apply_apply]
            apply Prod.ext
            · ext j
              change ((e₀ k).symm ⟨compOfSlot ⟨invVFun P, hinv_li P⟩ ⟨k, j⟩, _⟩).1 = ((P k).1 j).1
              rw [hσ j]
            · funext j; apply Subtype.ext; funext t
              dsimp only [invVFun]
              exact hsymm (hσ j _) (((P k).2 j).1 t) _ }
      rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_pi]
      simp_rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, card_linearIndependent_eq_numIndepOpTuples]
      rw [Finset.prod_coe_sort (Finset.Icc 1 n)
        fun k ↦ (m k)! * (numIndepOpTuples q k k) ^ m k]
      exact Finset.prod_congr rfl fun k _ ↦ mul_comm _ _
    have hmul : Nat.card Cls * denom = numIndepOpTuples q n r := by
      rw [← hTup_eq]; exact card_fiber_const_mul toCls denom hcard_fiber
    refine ⟨hmul, ?_⟩
    change Nat.card Cls = numMCMInClass q n m
    rw [numMCMInClass_def]
    change Nat.card Cls = numIndepOpTuples q n r / denom
    rw [← hmul, Nat.mul_div_cancel _ hdenom_pos]
  · have hlt : n < r := Nat.lt_of_not_le hr
    have _ : IsEmpty Cls := ⟨fun ⟨M, parts, hmcm, hU, hm_parts⟩ ↦ by
      have hsum_parts : modelRank M = ∑ C ∈ parts, modelRank C := by
        rw [← hU]; exact (hmcm.modelRank_eq_sum_and_dim hq).1
      have hmaps : ∀ C ∈ parts, modelRank C ∈ Finset.Icc 1 n := fun C hC ↦
        Finset.mem_Icc.mpr ⟨hmcm.rank_pos hq hC, modelRank_le_n hq C⟩
      have hrank_eq : modelRank M = r := by
        rw [hsum_parts, ← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_congr rfl (fun C hC ↦ (Finset.mem_filter.mp hC).2),
          Finset.sum_const, smul_eq_mul, mul_comm, ← mcmRankMult_def, hm_parts k]
      have hle := modelRank_le_n hq M
      omega⟩
    have hcard0 : Nat.card Cls = 0 := Nat.card_of_isEmpty
    have hnum0 : numIndepOpTuples q n r = 0 := numIndepOpTuples_eq_zero_of_lt hq hlt
    refine ⟨by rw [hcard0, zero_mul, hnum0], ?_⟩
    change Nat.card Cls = numMCMInClass q n m
    rw [hcard0, numMCMInClass_def]
    change 0 = numIndepOpTuples q n r / denom
    rw [hnum0, Nat.zero_div]

/-- Benchmark verification from Section 5.2: for $q = 3, n = 3$, the gauge-equivalence class
corresponding to partition $\{1, 2\}$ ($m_1 = 1, m_2 = 1$) contains exactly `117` MCMs. -/
theorem numMCM_q3_n3_example :
    let m : ℕ → ℕ := fun k ↦ if k = 1 ∨ k = 2 then 1 else 0
    Nat.card {M : Finset (InteractionVec 3 3) //
        ∃ parts : Finset (Finset (InteractionVec 3 3)),
          IsMCMPartition parts ∧ parts.biUnion id = M ∧ ∀ k, mcmRankMult parts k = m k} = 117 ∧
      numMCMInClass 3 3 m = 117 := by
  intro m
  have hm_supp : ∀ k, k ∉ Finset.Icc 1 3 → m k = 0 := fun k hk ↦ by
    have hk' : ¬(1 ≤ k ∧ k ≤ 3) := by simpa [Finset.mem_Icc] using hk
    have hnot : ¬(k = 1 ∨ k = 2) := by omega
    simp [m, hnot]
  have hcard_eq := (card_mcmInClass_eq (q := 3) (n := 3) (by decide) m hm_supp).2
  have hsum : ∑ k ∈ Finset.Icc 1 3, k * m k = 3 := by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide), Finset.Icc_self,
      Finset.sum_singleton]
    simp [m]
  have h31 : numIndepOpTuples 3 1 1 = 2 := by
    rw [numIndepOpTuples_prime Nat.prime_three]; norm_num
  have h32 : numIndepOpTuples 3 2 2 = 48 := by
    rw [numIndepOpTuples_prime Nat.prime_three, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have h33 : numIndepOpTuples 3 3 3 = 11232 := by
    rw [numIndepOpTuples_prime Nat.prime_three, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one]
    norm_num
  have hnum : numMCMInClass 3 3 m = 117 := by
    rw [numMCMInClass_def, hsum, h33, Finset.prod_Icc_succ_top (by decide),
      Finset.prod_Icc_succ_top (by decide), Finset.Icc_self, Finset.prod_singleton]
    simp only [m, or_true, true_or, ↓reduceIte, pow_one, Nat.factorial_one, mul_one,
      (by decide : ¬(3 = 1 ∨ 3 = 2)), pow_zero, Nat.factorial_zero]
    rw [h31, h32]
    norm_num
  exact ⟨hcard_eq.trans hnum, hnum⟩

end Papers.arxiv_2606_03429

