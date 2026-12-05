module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Bec, Thomas Le Corre, Aurélien
   Garivier, "On Minimum Divergence for Distribution Reconstruction", arXiv:2610.21872,
   https://arxiv.org/abs/2610.21872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21872.FiberReduction

import Mathlib.LinearAlgebra.Determinant

/-!
# Common `n = 2d + 1` Configuration for Bounded-Fiber Moment Families

Construction of the common $n = 2d + 1$ anchored configuration (`P`, `Q`, and test point `x_ℓ`)
and proof that $h'$ is constant on $(0, \infty)$ whenever every value of $(T^1, \dots, T^k)$ is
attained at most twice on $\mathbb{R}$, from Section 4 (`\label{s:Proof}`, lines 1038–1117) of
Justin Bec, Thomas Le Corre, and Aurélien Garivier, *On Minimum Divergence for Distribution
Reconstruction* (`arXiv:2610.21872`).

## Main declarations

* `deriv_fLegendreDualAux_eq_of_atMostTwo`: common $n = 2d + 1$ configuration showing $h'$ is
  constant on $(0, \infty)$ when every value of $(T^1, \dots, T^k)$ is attained at most twice.

## Source correspondence

* `preprint.tex`: `\label{s:Proof}` (lines 1038–1117).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2610_21872

/-! ### Common `n = 2d + 1` configuration when every fiber has size at most two -/

section AtMostTwo

private lemma isUnit_det_of_evalEquiv {k d : ℕ} {T : Fin (k + 1) → ℝ → ℝ}
    {yQ : Fin d → ℝ} (hyQ : ∀ q, yQ q ∉ finSupportUnion T)
    (eQ : restrictedMomentSpan T ≃ₗ[ℝ] (Fin d → ℝ))
    (heQ : ∀ (f : restrictedMomentSpan T) (q : Fin d), eQ f q = f.1 ⟨yQ q, hyQ q⟩)
    (b : Module.Basis (Fin d) ℝ (restrictedMomentSpan T)) :
    IsUnit (Matrix.of fun m q : Fin d ↦ (b m).1 ⟨yQ q, hyQ q⟩).det := by
  let v' : Module.Basis (Fin d) ℝ (Fin d → ℝ) := Pi.basisFun ℝ (Fin d)
  let G : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun m q : Fin d ↦ (b m).1 ⟨yQ q, hyQ q⟩
  have hmat : LinearMap.toMatrix b v' eQ.toLinearMap = G.transpose := by
    refine Matrix.ext fun q m ↦ ?_
    simp [v', G, LinearMap.toMatrix_apply, Pi.basisFun_repr, heQ]
  have hu : IsUnit G.transpose.det := by
    rw [← hmat]
    exact LinearEquiv.isUnit_det eQ b v'
  rwa [Matrix.det_transpose] at hu

private lemma sum_three_parts {d : ℕ} {yP yQ : Fin d → ℝ} {xℓ : ℝ}
    (hyP_inj : Function.Injective yP) (hyQ_inj : Function.Injective yQ)
    (hPQ : ∀ p q, yP p ≠ yQ q) (hPℓ : ∀ p, yP p ≠ xℓ) (hQℓ : ∀ q, yQ q ≠ xℓ)
    {X : Finset ℝ} (hX : X = Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {xℓ})
    (φ : ↥X → ℝ) :
    (∑ x : ↥X, φ x) =
      (∑ p : Fin d, φ ⟨yP p, hX.symm ▸ Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))⟩) +
      (∑ q : Fin d, φ ⟨yQ q, hX.symm ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)))⟩) +
      φ ⟨xℓ, hX.symm ▸ Finset.mem_union_right _ (Finset.mem_singleton_self xℓ)⟩ := by
  have hSP_inj : Function.Injective (fun p : Fin d ↦ (⟨yP p, hX.symm ▸ Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))⟩ : ↥X)) :=
    fun _ _ h ↦ hyP_inj (congrArg Subtype.val h)
  have hSQ_inj : Function.Injective (fun q : Fin d ↦ (⟨yQ q, hX.symm ▸ Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)))⟩ : ↥X)) :=
    fun _ _ h ↦ hyQ_inj (congrArg Subtype.val h)
  let SP : Finset ↥X := Finset.univ.map ⟨_, hSP_inj⟩
  let SQ : Finset ↥X := Finset.univ.map ⟨_, hSQ_inj⟩
  let zℓ : ↥X := ⟨xℓ, hX.symm ▸ Finset.mem_union_right _ (Finset.mem_singleton_self xℓ)⟩
  have hdisj_PQ : Disjoint SP SQ := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    rcases Finset.mem_map.mp hxP with ⟨p, _, hp⟩
    rcases Finset.mem_map.mp hxQ with ⟨q, _, hq⟩
    exact hPQ p q (congrArg Subtype.val (hp.trans hq.symm))
  have hzℓ_not_PQ : zℓ ∉ SP ∪ SQ := by
    rw [Finset.mem_union, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases Finset.mem_map.mp h with ⟨p, _, hp⟩
      exact hPℓ p (congrArg Subtype.val hp)
    · rcases Finset.mem_map.mp h with ⟨q, _, hq⟩
      exact hQℓ q (congrArg Subtype.val hq)
  have huniv : (Finset.univ : Finset ↥X) = insert zℓ (SP ∪ SQ) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
    have hx : x.1 ∈ Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {xℓ} := hX ▸ x.2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with (⟨p, hp⟩ | ⟨q, hq⟩) | hℓ
    · exact Or.inr (Or.inl (Finset.mem_map.mpr ⟨p, Finset.mem_univ p, Subtype.ext hp⟩))
    · exact Or.inr (Or.inr (Finset.mem_map.mpr ⟨q, Finset.mem_univ q, Subtype.ext hq⟩))
    · exact Or.inl (Subtype.ext hℓ)
  rw [huniv, Finset.sum_insert hzℓ_not_PQ, Finset.sum_union hdisj_PQ]
  dsimp only [SP, SQ]
  rw [Finset.sum_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  ring

private lemma anchoredConfig_eq_w {k : ℕ} {f : ℝ → ℝ} {T : Fin (k + 1) → ℝ → ℝ}
    {c₁ c₂ : AnchoredConfig f T} (h : c₁ = c₂) (x : ↥c₁.X) :
    c₁.w x = c₂.w ⟨x.1, h ▸ x.2⟩ := by subst h; rfl

private lemma anchoredConfig_eq_nuStar {k : ℕ} {f : ℝ → ℝ} {T : Fin (k + 1) → ℝ → ℝ}
    {c₁ c₂ : AnchoredConfig f T} (h : c₁ = c₂) (x : ↥c₁.X) :
    c₁.nuStar x = c₂.nuStar ⟨x.1, h ▸ x.2⟩ := by subst h; rfl

private lemma exists_anchoredFamily_atMostTwo {k : ℕ}
    {T : Fin (k + 1) → ℝ → ℝ} (hT : IsFreeMomentFamily T)
    {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f) (hf1 : deriv f 1 = 0)
    {j : Fin k}
    (hj_ne : ∀ C : Set ℝ, C.Finite → ∃ y₁ y₂ : ℝ,
      y₁ ∉ finSupportUnion T ∪ C ∧ y₂ ∉ finSupportUnion T ∪ C ∧ T j.succ y₁ ≠ T j.succ y₂)
    {yQ yP : Fin (restrictedMomentDim T) → ℝ}
    (hyQ_inj : Function.Injective yQ) (hyP_inj : Function.Injective yP)
    (hPQ : ∀ p q, yP p ≠ yQ q)
    {κ Λ : Fin (restrictedMomentDim T)} (hT_lt : T j.succ (yQ κ) < T j.succ (yQ Λ)) :
    let d := restrictedMomentDim T
    ∃ (xℓ : ℝ) (_ : xℓ ∉ finSupportUnion T)
      (_ : ∀ p, yP p ≠ xℓ) (_ : ∀ q, yQ q ≠ xℓ)
      (δ₀ : ℝ) (c_fam : ℝ → AnchoredConfig f T)
      (wFn : ℝ → ℝ) (nuP nuQ : ℝ → Fin d → ℝ) (nuL : ℝ → ℝ),
      0 < δ₀ ∧
      (∀ p, Continuous fun ε ↦ nuP ε p) ∧
      (∀ q, Continuous fun ε ↦ nuQ ε q) ∧
      Continuous nuL ∧
      (∀ p, nuP 0 p = 0) ∧
      nuL 0 = 0 ∧
      (∀ q, 0 < nuQ 0 q) ∧
      (∀ q, 0 < wFn (yQ q)) ∧
      0 < wFn xℓ ∧
      (deriv (deriv f) 1 ≠ 0 → ∀ x, wFn x = (deriv (deriv f) 1)⁻¹) ∧
      T j.succ xℓ ≠
        (∑ q : Fin d, nuQ 0 q * wFn (yQ q) * T j.succ (yQ q)) /
          (∑ q : Fin d, nuQ 0 q * wFn (yQ q)) ∧
      ∀ ε ∈ Set.Ioo 0 δ₀,
        let X : Finset ℝ := Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {xℓ}
        (c_fam ε).X = X ∧
        (∀ x : ↥(c_fam ε).X, (c_fam ε).w x = wFn x.1) ∧
        (∀ p : Fin d, ∀ x : ↥(c_fam ε).X, x.1 = yP p → (c_fam ε).nuStar x = nuP ε p) ∧
        (∀ q : Fin d, ∀ x : ↥(c_fam ε).X, x.1 = yQ q → (c_fam ε).nuStar x = nuQ ε q) ∧
        (∀ x : ↥(c_fam ε).X, x.1 = xℓ → (c_fam ε).nuStar x = nuL ε) := by
  intro d
  obtain ⟨y', y'', hy'_not, hy''_not, hy_ne⟩ :=
    hj_ne (Set.range yQ ∪ Set.range yP) ((Set.finite_range yQ).union (Set.finite_range yP))
  have hy'_notB : y' ∉ finSupportUnion T := fun h ↦ hy'_not (Or.inl h)
  have hy''_notB : y'' ∉ finSupportUnion T := fun h ↦ hy''_not (Or.inl h)
  have hy'_notQ : ∀ q, yQ q ≠ y' := fun q h ↦ hy'_not (Or.inr (Or.inl ⟨q, h⟩))
  have hy''_notQ : ∀ q, yQ q ≠ y'' := fun q h ↦ hy''_not (Or.inr (Or.inl ⟨q, h⟩))
  have hy'_notP : ∀ p, yP p ≠ y' := fun p h ↦ hy'_not (Or.inr (Or.inr ⟨p, h⟩))
  have hy''_notP : ∀ p, yP p ≠ y'' := fun p h ↦ hy''_not (Or.inr (Or.inr ⟨p, h⟩))
  have hd_pos : 0 < d := one_le_restrictedMomentDim hT.apply_zero
  by_cases hf2 : deriv (deriv f) 1 = 0
  · let yAll : Fin (d + (d + 2)) → ℝ := Fin.addCases yQ (Fin.addCases yP ![y', y''])
    let κ' : Fin (d + (d + 2)) := Fin.castAdd (d + 2) κ
    let Λ' : Fin (d + (d + 2)) := Fin.castAdd (d + 2) Λ
    have hyAll_κ : yAll κ' = yQ κ := by simp [yAll, κ']
    have hyAll_Λ : yAll Λ' = yQ Λ := by simp [yAll, Λ']
    have hT_lt' : T j.succ (yAll κ') < T j.succ (yAll Λ') := by
      rwa [hyAll_κ, hyAll_Λ]
    obtain ⟨θ₀, θ₁, hθ₁_pos, hm_all, _, hanch⟩ :=
      exists_nondegenerate_anchor hf hf1 yAll j κ' Λ' hT_lt'
    let θ : Fin (k + 1) → ℝ := Fin.cons θ₀ (Pi.single j θ₁)
    have hdot (x : ℝ) : ∑ l : Fin (k + 1), θ l * T l x = θ₀ + θ₁ * T j.succ x := by
      rw [Fin.sum_univ_succ]
      simp only [θ, Fin.cons_zero, Fin.cons_succ, hT.apply_zero x, mul_one]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hm; simp [hm]
      · intro hj_mem; exact False.elim (hj_mem (Finset.mem_univ j))
    let pFn : ℝ → ℝ := fun x ↦ invFDeriv f (∑ l, θ l * T l x)
    let wFn : ℝ → ℝ := fun x ↦ (pFn x * deriv (deriv f) (pFn x))⁻¹
    have hm_of_range : ∀ x ∈ Set.range yAll,
        ∑ l : Fin (k + 1), θ l * T l x ∈ fDerivRange f \ (deriv f '' fCriticalSet f) := by
      rintro _ ⟨i, rfl⟩
      rw [hdot]
      exact hm_all i
    have hyQ_range : ∀ q : Fin d, yQ q ∈ Set.range yAll := fun q ↦
      ⟨Fin.castAdd (d + 2) q, by simp [yAll]⟩
    have hyP_range : ∀ p : Fin d, yP p ∈ Set.range yAll := fun p ↦
      ⟨Fin.natAdd d (Fin.castAdd 2 p), by simp [yAll]⟩
    have hy'_range : y' ∈ Set.range yAll :=
      ⟨Fin.natAdd d (Fin.natAdd d 0), by simp [yAll]⟩
    have hy''_range : y'' ∈ Set.range yAll :=
      ⟨Fin.natAdd d (Fin.natAdd d 1), by simp [yAll]⟩
    have hw_pos_of_range : ∀ x ∈ Set.range yAll, 0 < wFn x := fun x hx ↦ by
      have hmx := hm_of_range x hx
      have hp_pos : 0 < pFn x := invFDeriv_pos hmx.1
      have hd2_pos : 0 < deriv (deriv f) (pFn x) :=
        ((mem_fDerivRange_sdiff_image_fCriticalSet_iff hf).mp hmx).2
      exact inv_pos.mpr (mul_pos hp_pos hd2_pos)
    have hanch_of : ∀ (xℓ : ℝ), xℓ ∈ Set.range yAll →
        (∀ p : Fin d, yP p ≠ xℓ) → (∀ q : Fin d, yQ q ≠ xℓ) →
        let X : Finset ℝ := Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {xℓ}
        have hyκ_X : yAll κ' ∈ X := by
          rw [hyAll_κ]
          exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ)))
        have hyΛ_X : yAll Λ' ∈ X := by
          rw [hyAll_Λ]
          exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ Λ)))
        let A : Finset ↥X := Finset.univ.filter fun x : ↥X ↦ x.1 ∈ Set.range yP ∨ x.1 = xℓ
        let B : Finset ↥X := Finset.univ.filter fun x : ↥X ↦
          x.1 ∈ Set.range yQ ∧ x.1 ≠ yQ κ ∧ x.1 ≠ yQ Λ
        ∃ (δ : ℝ) (lamK lamL : ℝ × ℝ → ℝ),
          0 < δ ∧ Continuous lamK ∧ Continuous lamL ∧
          ∀ q ∈ Set.Icc 0 δ ×ˢ Set.Icc 0 δ,
            0 < lamK q ∧ 0 < lamL q ∧
            lamK q + lamL q + q.1 * A.card + q.2 * B.card = 1 ∧
            lamK q * invFDeriv f (θ₀ + θ₁ * T j.succ (yAll κ')) +
              lamL q * invFDeriv f (θ₀ + θ₁ * T j.succ (yAll Λ')) +
              q.1 * ∑ x ∈ A, invFDeriv f (∑ l, θ l * T l x.1) +
              q.2 * ∑ x ∈ B, invFDeriv f (∑ l, θ l * T l x.1) = 1 := by
      intro xℓ hxℓ_range hPℓ hQℓ X hyκ_X hyΛ_X A B
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
        rcases hxB with ⟨⟨q, hq⟩, _, _⟩
        rcases hxA with ⟨p, hp⟩ | hℓ
        · exact hPQ p q (hp.trans hq.symm)
        · exact hQℓ q (hq.trans hℓ)
      have hAB_union : A ∪ B = (Finset.univ.erase ⟨yAll κ', hyκ_X⟩).erase ⟨yAll Λ', hyΛ_X⟩ := by
        ext x
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true, hyAll_κ, hyAll_Λ]
        have hx : x.1 ∈ Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {xℓ} := x.2
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hx
        constructor
        · rintro ((⟨p, hp⟩ | hℓ) | ⟨_, hneκ, hneΛ⟩)
          · exact ⟨fun h ↦ hPQ p Λ (hp.trans (congrArg Subtype.val h)),
              fun h ↦ hPQ p κ (hp.trans (congrArg Subtype.val h))⟩
          · exact ⟨fun h ↦ hQℓ Λ (hℓ.symm.trans (congrArg Subtype.val h)).symm,
              fun h ↦ hQℓ κ (hℓ.symm.trans (congrArg Subtype.val h)).symm⟩
          · exact ⟨fun h ↦ hneΛ (congrArg Subtype.val h),
              fun h ↦ hneκ (congrArg Subtype.val h)⟩
        · rintro ⟨hneΛ, hneκ⟩
          have hneΛ' : x.1 ≠ yQ Λ := fun h ↦ hneΛ (Subtype.ext h)
          have hneκ' : x.1 ≠ yQ κ := fun h ↦ hneκ (Subtype.ext h)
          rcases hx with (⟨p, hp⟩ | ⟨q, hq⟩) | hℓ
          · exact Or.inl (Or.inl ⟨p, hp⟩)
          · exact Or.inr ⟨⟨q, hq⟩, hneκ', hneΛ'⟩
          · exact Or.inl (Or.inr hℓ)
      have hX_sub : ∀ x ∈ X, x ∈ Set.range yAll := fun x hx ↦ by
        simp only [X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hx
        rcases hx with (⟨p, rfl⟩ | ⟨q, rfl⟩) | rfl
        · exact hyP_range p
        · exact hyQ_range q
        · exact hxℓ_range
      exact hanch X hX_sub hyκ_X hyΛ_X A B hAB_disj hAB_union
    obtain ⟨δ', lamK', lamL', hδ'_pos, hcontK', hcontL', hsol'⟩ :=
      hanch_of y' hy'_range hy'_notP hy'_notQ
    obtain ⟨δ'', lamK'', lamL'', hδ''_pos, hcontK'', hcontL'', hsol''⟩ :=
      hanch_of y'' hy''_range hy''_notP hy''_notQ
    let η : ℝ := min (min δ' δ'') 1 / 2
    have hη_pos : 0 < η := half_pos (lt_min (lt_min hδ'_pos hδ''_pos) zero_lt_one)
    have hη_le' : η ≤ δ' := by
      have : min (min δ' δ'') 1 ≤ δ' := (min_le_left _ _).trans (min_le_left _ _)
      dsimp [η]; linarith
    have hη_le'' : η ≤ δ'' := by
      have : min (min δ' δ'') 1 ≤ δ'' := (min_le_left _ _).trans (min_le_right _ _)
      dsimp [η]; linarith
    have h0η' : ((0 : ℝ), η) ∈ Set.Icc 0 δ' ×ˢ Set.Icc 0 δ' :=
      ⟨⟨le_rfl, hδ'_pos.le⟩, ⟨hη_pos.le, hη_le'⟩⟩
    have h0η'' : ((0 : ℝ), η) ∈ Set.Icc 0 δ'' ×ˢ Set.Icc 0 δ'' :=
      ⟨⟨le_rfl, hδ''_pos.le⟩, ⟨hη_pos.le, hη_le''⟩⟩
    obtain ⟨hK'0, hL'0, hsum1', hsump'⟩ := hsol' (0, η) h0η'
    obtain ⟨hK''0, hL''0, hsum1'', hsump''⟩ := hsol'' (0, η) h0η''
    have hKL_eq : lamK' (0, η) = lamK'' (0, η) ∧ lamL' (0, η) = lamL'' (0, η) := by
      let X' : Finset ℝ := Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {y'}
      let X'' : Finset ℝ := Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {y''}
      let B' : Finset ↥X' := Finset.univ.filter fun x : ↥X' ↦
        x.1 ∈ Set.range yQ ∧ x.1 ≠ yQ κ ∧ x.1 ≠ yQ Λ
      let B'' : Finset ↥X'' := Finset.univ.filter fun x : ↥X'' ↦
        x.1 ∈ Set.range yQ ∧ x.1 ≠ yQ κ ∧ x.1 ≠ yQ Λ
      let eB : B' ≃ B'' :=
        { toFun := fun ⟨x, hx⟩ ↦
            ⟨⟨x.1, by
              obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hx).2.1
              rw [← hq]
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_univ q)))⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩
          invFun := fun ⟨x, hx⟩ ↦
            ⟨⟨x.1, by
              obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hx).2.1
              rw [← hq]
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_univ q)))⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      have hB_card : B'.card = B''.card := by
        rw [← Fintype.card_coe B', ← Fintype.card_coe B'']
        exact Fintype.card_congr eB
      have hB_sum :
          (∑ x ∈ B', invFDeriv f (∑ l, θ l * T l x.1)) =
            ∑ x ∈ B'', invFDeriv f (∑ l, θ l * T l x.1) := by
        rw [← Finset.sum_coe_sort B', ← Finset.sum_coe_sort B'']
        exact Fintype.sum_equiv eB _ _ fun _ ↦ rfl
      simp only [zero_mul, add_zero, hyAll_κ, hyAll_Λ] at hsum1' hsum1'' hsump' hsump''
      change lamK' (0, η) + lamL' (0, η) + η * (B'.card : ℝ) = 1 at hsum1'
      change lamK'' (0, η) + lamL'' (0, η) + η * (B''.card : ℝ) = 1 at hsum1''
      change lamK' (0, η) * invFDeriv f (θ₀ + θ₁ * T j.succ (yQ κ)) +
        lamL' (0, η) * invFDeriv f (θ₀ + θ₁ * T j.succ (yQ Λ)) +
        η * ∑ x ∈ B', invFDeriv f (∑ l, θ l * T l x.1) = 1 at hsump'
      change lamK'' (0, η) * invFDeriv f (θ₀ + θ₁ * T j.succ (yQ κ)) +
        lamL'' (0, η) * invFDeriv f (θ₀ + θ₁ * T j.succ (yQ Λ)) +
        η * ∑ x ∈ B'', invFDeriv f (∑ l, θ l * T l x.1) = 1 at hsump''
      rw [hB_card] at hsum1'
      rw [hB_sum] at hsump'
      have hp_lt : invFDeriv f (θ₀ + θ₁ * T j.succ (yQ κ)) <
          invFDeriv f (θ₀ + θ₁ * T j.succ (yQ Λ)) :=
        strictMonoOn_invFDeriv hf (by simpa [hyAll_κ] using (hm_all κ').1)
          (by simpa [hyAll_Λ] using (hm_all Λ').1)
          (by linarith [mul_lt_mul_of_pos_left hT_lt hθ₁_pos])
      have hp_ne : invFDeriv f (θ₀ + θ₁ * T j.succ (yQ Λ)) -
          invFDeriv f (θ₀ + θ₁ * T j.succ (yQ κ)) ≠ 0 :=
        (sub_pos.mpr hp_lt).ne'
      have hK_diff : (lamK' (0, η) - lamK'' (0, η)) *
          (invFDeriv f (θ₀ + θ₁ * T j.succ (yQ Λ)) -
            invFDeriv f (θ₀ + θ₁ * T j.succ (yQ κ))) = 0 := by
        linear_combination (hsum1' - hsum1'') *
          invFDeriv f (θ₀ + θ₁ * T j.succ (yQ Λ)) - (hsump' - hsump'')
      have hK_eq : lamK' (0, η) = lamK'' (0, η) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hK_diff).resolve_right hp_ne)
      exact ⟨hK_eq, by linarith⟩
    let nuQ0 : Fin d → ℝ := fun q ↦
      (if q = κ then lamK' (0, η) else if q = Λ then lamL' (0, η) else η) * pFn (yQ q)
    let τ0 : ℝ :=
      (∑ q : Fin d, nuQ0 q * wFn (yQ q) * T j.succ (yQ q)) /
        (∑ q : Fin d, nuQ0 q * wFn (yQ q))
    have hmain : ∀ (xℓ δ1 : ℝ) (lamK lamL : ℝ × ℝ → ℝ),
        xℓ ∉ finSupportUnion T → (∀ p, yP p ≠ xℓ) → (∀ q, yQ q ≠ xℓ) →
        xℓ ∈ Set.range yAll → T j.succ xℓ ≠ τ0 → 0 < δ1 → η ≤ δ1 →
        Continuous lamK → Continuous lamL →
        lamK (0, η) = lamK' (0, η) → lamL (0, η) = lamL' (0, η) →
        (let X : Finset ℝ := Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {xℓ}
         let A : Finset ↥X := Finset.univ.filter fun x : ↥X ↦ x.1 ∈ Set.range yP ∨ x.1 = xℓ
         let B : Finset ↥X := Finset.univ.filter fun x : ↥X ↦
           x.1 ∈ Set.range yQ ∧ x.1 ≠ yQ κ ∧ x.1 ≠ yQ Λ
         ∀ q ∈ Set.Icc 0 δ1 ×ˢ Set.Icc 0 δ1,
           0 < lamK q ∧ 0 < lamL q ∧
           lamK q + lamL q + q.1 * A.card + q.2 * B.card = 1 ∧
           lamK q * invFDeriv f (θ₀ + θ₁ * T j.succ (yAll κ')) +
             lamL q * invFDeriv f (θ₀ + θ₁ * T j.succ (yAll Λ')) +
             q.1 * ∑ x ∈ A, invFDeriv f (∑ l, θ l * T l x.1) +
             q.2 * ∑ x ∈ B, invFDeriv f (∑ l, θ l * T l x.1) = 1) →
        ∃ (xℓ : ℝ) (hxℓ_not : xℓ ∉ finSupportUnion T)
          (hPℓ : ∀ p, yP p ≠ xℓ) (hQℓ : ∀ q, yQ q ≠ xℓ)
          (δ₀ : ℝ) (c_fam : ℝ → AnchoredConfig f T)
          (wFn' : ℝ → ℝ) (nuP nuQ : ℝ → Fin d → ℝ) (nuL : ℝ → ℝ),
          0 < δ₀ ∧
          (∀ p, Continuous fun ε ↦ nuP ε p) ∧
          (∀ q, Continuous fun ε ↦ nuQ ε q) ∧
          Continuous nuL ∧
          (∀ p, nuP 0 p = 0) ∧
          nuL 0 = 0 ∧
          (∀ q, 0 < nuQ 0 q) ∧
          (∀ q, 0 < wFn' (yQ q)) ∧
          0 < wFn' xℓ ∧
          (deriv (deriv f) 1 ≠ 0 → ∀ x, wFn' x = (deriv (deriv f) 1)⁻¹) ∧
          T j.succ xℓ ≠
            (∑ q : Fin d, nuQ 0 q * wFn' (yQ q) * T j.succ (yQ q)) /
              (∑ q : Fin d, nuQ 0 q * wFn' (yQ q)) ∧
          ∀ ε ∈ Set.Ioo 0 δ₀,
            let X : Finset ℝ := Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {xℓ}
            (c_fam ε).X = X ∧
            (∀ x : ↥(c_fam ε).X, (c_fam ε).w x = wFn' x.1) ∧
            (∀ p : Fin d, ∀ x : ↥(c_fam ε).X, x.1 = yP p → (c_fam ε).nuStar x = nuP ε p) ∧
            (∀ q : Fin d, ∀ x : ↥(c_fam ε).X, x.1 = yQ q → (c_fam ε).nuStar x = nuQ ε q) ∧
            (∀ x : ↥(c_fam ε).X, x.1 = xℓ → (c_fam ε).nuStar x = nuL ε) := by
      intro xℓ δ1 lamK lamL hxℓ_not hPℓ hQℓ hxℓ_range hxℓ_ne_τ0 hδ1_pos hη_le1
        hcontK hcontL hlamK0 hlamL0 hsol_xℓ
      let X : Finset ℝ := Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {xℓ}
      have hyκ_X : yAll κ' ∈ X := by
        rw [hyAll_κ]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ)))
      have hyΛ_X : yAll Λ' ∈ X := by
        rw [hyAll_Λ]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ Λ)))
      let A : Finset ↥X := Finset.univ.filter fun x : ↥X ↦ x.1 ∈ Set.range yP ∨ x.1 = xℓ
      let B : Finset ↥X := Finset.univ.filter fun x : ↥X ↦
        x.1 ∈ Set.range yQ ∧ x.1 ≠ yQ κ ∧ x.1 ≠ yQ Λ
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
        rcases hxB with ⟨⟨q, hq⟩, _, _⟩
        rcases hxA with ⟨p, hp⟩ | hℓ
        · exact hPQ p q (hp.trans hq.symm)
        · exact hQℓ q (hq.trans hℓ)
      have hAB_union :
          A ∪ B = (Finset.univ.erase ⟨yAll κ', hyκ_X⟩).erase ⟨yAll Λ', hyΛ_X⟩ := by
        ext x
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true, hyAll_κ, hyAll_Λ]
        have hx : x.1 ∈ Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {xℓ} := x.2
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hx
        constructor
        · rintro ((⟨p, hp⟩ | hℓ) | ⟨_, hneκ, hneΛ⟩)
          · exact ⟨fun h ↦ hPQ p Λ (hp.trans (congrArg Subtype.val h)),
              fun h ↦ hPQ p κ (hp.trans (congrArg Subtype.val h))⟩
          · exact ⟨fun h ↦ hQℓ Λ (hℓ.symm.trans (congrArg Subtype.val h)).symm,
              fun h ↦ hQℓ κ (hℓ.symm.trans (congrArg Subtype.val h)).symm⟩
          · exact ⟨fun h ↦ hneΛ (congrArg Subtype.val h),
              fun h ↦ hneκ (congrArg Subtype.val h)⟩
        · rintro ⟨hneΛ, hneκ⟩
          have hneΛ' : x.1 ≠ yQ Λ := fun h ↦ hneΛ (Subtype.ext h)
          have hneκ' : x.1 ≠ yQ κ := fun h ↦ hneκ (Subtype.ext h)
          rcases hx with (⟨p, hp⟩ | ⟨q, hq⟩) | hℓ
          · exact Or.inl (Or.inl ⟨p, hp⟩)
          · exact Or.inr ⟨⟨q, hq⟩, hneκ', hneΛ'⟩
          · exact Or.inl (Or.inr hℓ)
      have hX_sub : ∀ x ∈ X, x ∈ Set.range yAll := fun x hx ↦ by
        simp only [X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hx
        rcases hx with (⟨p, rfl⟩ | ⟨q, rfl⟩) | rfl
        · exact hyP_range p
        · exact hyQ_range q
        · exact hxℓ_range
      have hm_X : ∀ x : ↥X,
          ∑ l : Fin (k + 1), θ l * T l x.1 ∈ fDerivRange f \ (deriv f '' fCriticalSet f) :=
        fun x ↦ hm_of_range x.1 (hX_sub x.1 x.2)
      have hy_ne' : yAll κ' ≠ yAll Λ' := fun h ↦ hT_lt'.ne (congrArg (T j.succ) h)
      let δ₀ : ℝ := min δ1 1
      have hδ₀_pos : 0 < δ₀ := lt_min hδ1_pos zero_lt_one
      let c_fam : ℝ → AnchoredConfig f T := fun ε ↦
        if hε : ε ∈ Set.Ioo 0 δ₀ then
          let hq_mem : (ε, η) ∈ Set.Icc 0 δ1 ×ˢ Set.Icc 0 δ1 :=
            ⟨⟨hε.1.le, hε.2.le.trans (min_le_left _ _)⟩, ⟨hη_pos.le, hη_le1⟩⟩
          let hs := hsol_xℓ (ε, η) hq_mem
          let hs_p :
              lamK (ε, η) * invFDeriv f (∑ l, θ l * T l (yAll κ')) +
              lamL (ε, η) * invFDeriv f (∑ l, θ l * T l (yAll Λ')) +
              ε * ∑ x ∈ A, invFDeriv f (∑ l, θ l * T l x.1) +
              η * ∑ x ∈ B, invFDeriv f (∑ l, θ l * T l x.1) = 1 := by
            simpa only [← hdot] using hs.2.2.2
          AnchoredConfig.ofNondegenerateAnchor θ X yAll κ' Λ' hyκ_X hyΛ_X hy_ne' A B
            hAB_disj hAB_union hm_X lamK lamL ε η hε.1 hη_pos hs.1 hs.2.1 hs.2.2.1 hs_p
        else
          let ε' : ℝ := δ₀ / 2
          let hε'_pos : 0 < ε' := half_pos hδ₀_pos
          let hq_mem : (ε', η) ∈ Set.Icc 0 δ1 ×ˢ Set.Icc 0 δ1 :=
            ⟨⟨hε'_pos.le, (half_lt_self hδ₀_pos).le.trans (min_le_left _ _)⟩,
              ⟨hη_pos.le, hη_le1⟩⟩
          let hs := hsol_xℓ (ε', η) hq_mem
          let hs_p :
              lamK (ε', η) * invFDeriv f (∑ l, θ l * T l (yAll κ')) +
              lamL (ε', η) * invFDeriv f (∑ l, θ l * T l (yAll Λ')) +
              ε' * ∑ x ∈ A, invFDeriv f (∑ l, θ l * T l x.1) +
              η * ∑ x ∈ B, invFDeriv f (∑ l, θ l * T l x.1) = 1 := by
            simpa only [← hdot] using hs.2.2.2
          AnchoredConfig.ofNondegenerateAnchor θ X yAll κ' Λ' hyκ_X hyΛ_X hy_ne' A B
            hAB_disj hAB_union hm_X lamK lamL ε' η hε'_pos hη_pos hs.1 hs.2.1 hs.2.2.1 hs_p
      let nuP : ℝ → Fin d → ℝ := fun ε p ↦ ε * pFn (yP p)
      let nuQ : ℝ → Fin d → ℝ := fun ε q ↦
        (if q = κ then lamK (ε, η) else if q = Λ then lamL (ε, η) else η) * pFn (yQ q)
      let nuL : ℝ → ℝ := fun ε ↦ ε * pFn xℓ
      refine ⟨xℓ, hxℓ_not, hPℓ, hQℓ, δ₀, c_fam, wFn, nuP, nuQ, nuL, hδ₀_pos,
        fun p ↦ continuous_id.mul continuous_const,
        fun q ↦ ?_,
        continuous_id.mul continuous_const,
        fun p ↦ by simp [nuP],
        by simp [nuL],
        fun q ↦ ?_,
        fun q ↦ hw_pos_of_range (yQ q) (hyQ_range q),
        hw_pos_of_range xℓ hxℓ_range,
        fun hf2' ↦ False.elim (hf2' hf2),
        ?_,
        fun ε hε ↦ ?_⟩
      · dsimp [nuQ]
        have hpair : Continuous fun ε : ℝ ↦ (ε, η) := continuous_id.prodMk continuous_const
        by_cases h1 : q = κ
        · simp only [h1, ↓reduceIte]
          exact (hcontK.comp hpair).mul continuous_const
        · simp only [h1, ↓reduceIte]
          by_cases h2 : q = Λ
          · simp only [h2, ↓reduceIte]
            exact (hcontL.comp hpair).mul continuous_const
          · simp only [h2, ↓reduceIte]
            exact continuous_const
      · dsimp [nuQ]
        have hp_pos : 0 < pFn (yQ q) := invFDeriv_pos (hm_of_range (yQ q) (hyQ_range q)).1
        refine mul_pos ?_ hp_pos
        split_ifs
        · simpa [hlamK0] using hK'0
        · simpa [hlamL0] using hL'0
        · exact hη_pos
      · have hnuQ_eq : ∀ q : Fin d, nuQ 0 q = nuQ0 q := fun q ↦ by
          dsimp [nuQ, nuQ0]
          rw [hlamK0, hlamL0]
        simpa only [hnuQ_eq] using hxℓ_ne_τ0
      · dsimp only
        let hq_mem : (ε, η) ∈ Set.Icc 0 δ1 ×ˢ Set.Icc 0 δ1 :=
          ⟨⟨hε.1.le, hε.2.le.trans (min_le_left _ _)⟩, ⟨hη_pos.le, hη_le1⟩⟩
        let hs := hsol_xℓ (ε, η) hq_mem
        let hs_p :
            lamK (ε, η) * invFDeriv f (∑ l, θ l * T l (yAll κ')) +
            lamL (ε, η) * invFDeriv f (∑ l, θ l * T l (yAll Λ')) +
            ε * ∑ x ∈ A, invFDeriv f (∑ l, θ l * T l x.1) +
            η * ∑ x ∈ B, invFDeriv f (∑ l, θ l * T l x.1) = 1 := by
          simpa only [← hdot] using hs.2.2.2
        let c₀ : AnchoredConfig f T :=
          AnchoredConfig.ofNondegenerateAnchor θ X yAll κ' Λ' hyκ_X hyΛ_X hy_ne' A B
            hAB_disj hAB_union hm_X lamK lamL ε η hε.1 hη_pos hs.1 hs.2.1 hs.2.2.1 hs_p
        have hc_eq : c_fam ε = c₀ := by
          dsimp [c_fam]
          exact dite_eq_left hε
        refine ⟨by rw [hc_eq]; rfl, ?_, ?_, ?_, ?_⟩
        · intro x
          rw [anchoredConfig_eq_w hc_eq x, AnchoredConfig.w_def, AnchoredConfig.p_def]
          erw [AnchoredConfig.ofNondegenerateAnchor_theta]
        · intro p x hx
          rw [anchoredConfig_eq_nuStar hc_eq x, AnchoredConfig.nuStar_def, AnchoredConfig.p_def]
          erw [AnchoredConfig.ofNondegenerateAnchor_lam, AnchoredConfig.ofNondegenerateAnchor_theta]
          dsimp only
          have hneκ : x.1 ≠ yAll κ' := by
            rw [hyAll_κ, hx]; exact hPQ p κ
          have hneΛ : x.1 ≠ yAll Λ' := by
            rw [hyAll_Λ, hx]; exact hPQ p Λ
          have hxX : x.1 ∈ X := by
            have hX : (c_fam ε).X = X := by rw [hc_eq]; rfl
            exact hX ▸ x.2
          have hmemA : (⟨x.1, hxX⟩ : ↥X) ∈ A := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inl ⟨p, hx.symm⟩
          simp only [hneκ, hneΛ, ↓reduceIte]
          erw [ite_eq_left hmemA]
          simp only [nuP, pFn, hx]
        · intro q x hx
          rw [anchoredConfig_eq_nuStar hc_eq x, AnchoredConfig.nuStar_def, AnchoredConfig.p_def]
          erw [AnchoredConfig.ofNondegenerateAnchor_lam, AnchoredConfig.ofNondegenerateAnchor_theta]
          dsimp only
          have hκ_iff : x.1 = yAll κ' ↔ q = κ := by
            rw [hyAll_κ, hx]
            exact ⟨fun h ↦ hyQ_inj h, fun h ↦ by rw [h]⟩
          have hΛ_iff : x.1 = yAll Λ' ↔ q = Λ := by
            rw [hyAll_Λ, hx]
            exact ⟨fun h ↦ hyQ_inj h, fun h ↦ by rw [h]⟩
          have hxX : x.1 ∈ X := by
            have hX : (c_fam ε).X = X := by rw [hc_eq]; rfl
            exact hX ▸ x.2
          have hnotA : (⟨x.1, hxX⟩ : ↥X) ∉ A := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
            refine ⟨?_, ?_⟩
            · rintro ⟨p, hp⟩; exact hPQ p q (hp.trans hx)
            · rw [hx]; exact hQℓ q
          dsimp only [nuQ, pFn]
          by_cases h1 : q = κ
          · have hxκ : x.1 = yAll κ' := hκ_iff.mpr h1
            simp only [h1, hxκ, hyAll_κ, ↓reduceIte]
          · by_cases h2 : q = Λ
            · have hxΛ : x.1 = yAll Λ' := hΛ_iff.mpr h2
              have hne_Λκ : Λ ≠ κ := fun h ↦ h1 (h2.trans h)
              simp only [h2, hxΛ, hyAll_Λ, hyAll_κ, hyQ_inj.ne hne_Λκ, hne_Λκ, ↓reduceIte]
            · have hxκ : x.1 ≠ yAll κ' := fun h ↦ h1 (hκ_iff.mp h)
              have hxΛ : x.1 ≠ yAll Λ' := fun h ↦ h2 (hΛ_iff.mp h)
              simp only [h1, h2, hxκ, hxΛ, ↓reduceIte]
              erw [ite_eq_right (fun h ↦ False.elim (hnotA h))]
              simp only [hx]
        · intro x hx
          rw [anchoredConfig_eq_nuStar hc_eq x, AnchoredConfig.nuStar_def, AnchoredConfig.p_def]
          erw [AnchoredConfig.ofNondegenerateAnchor_lam, AnchoredConfig.ofNondegenerateAnchor_theta]
          dsimp only
          have hneκ : x.1 ≠ yAll κ' := by
            rw [hyAll_κ, hx]; exact (hQℓ κ).symm
          have hneΛ : x.1 ≠ yAll Λ' := by
            rw [hyAll_Λ, hx]; exact (hQℓ Λ).symm
          have hxX : x.1 ∈ X := by
            have hX : (c_fam ε).X = X := by rw [hc_eq]; rfl
            exact hX ▸ x.2
          have hmemA : (⟨x.1, hxX⟩ : ↥X) ∈ A := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr hx
          simp only [hneκ, hneΛ, ↓reduceIte]
          erw [ite_eq_left hmemA]
          simp only [nuL, pFn, hx]
    by_cases hτ : T j.succ y' ≠ τ0
    · exact hmain y' δ' lamK' lamL' hy'_notB hy'_notP hy'_notQ hy'_range hτ hδ'_pos hη_le'
        hcontK' hcontL' rfl rfl hsol'
    · push Not at hτ
      have hτ'' : T j.succ y'' ≠ τ0 := by rw [hτ] at hy_ne; exact hy_ne.symm
      exact hmain y'' δ'' lamK'' lamL'' hy''_notB hy''_notP hy''_notQ hy''_range hτ'' hδ''_pos
        hη_le'' hcontK'' hcontL'' hKL_eq.1.symm hKL_eq.2.symm hsol''
  · let w₀ : ℝ := (deriv (deriv f) 1)⁻¹
    have hw₀_pos : 0 < w₀ :=
      inv_pos.mpr (lt_of_le_of_ne' (hf.deriv2_nonneg zero_lt_one) hf2)
    let nuQ0 : Fin d → ℝ := fun _ ↦ 1 / (d : ℝ)
    let τ0 : ℝ :=
      (∑ q : Fin d, nuQ0 q * w₀ * T j.succ (yQ q)) / (∑ q : Fin d, nuQ0 q * w₀)
    let xℓ : ℝ := if T j.succ y' ≠ τ0 then y' else y''
    have hxℓ_ne_τ0 : T j.succ xℓ ≠ τ0 := by
      by_cases h : T j.succ y' ≠ τ0
      · simp [xℓ, h]
      · push Not at h
        simp only [xℓ, h, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [h] at hy_ne
        exact hy_ne.symm
    have hxℓ_not : xℓ ∉ finSupportUnion T := by
      dsimp [xℓ]; split_ifs <;> assumption
    have hPℓ : ∀ p, yP p ≠ xℓ := fun p ↦ by
      by_cases h : T j.succ y' ≠ τ0
      · simp only [xℓ, h, ne_eq, not_false_eq_true, ↓reduceIte]; exact hy'_notP p
      · simp only [xℓ, h, ne_eq, ↓reduceIte]; exact hy''_notP p
    have hQℓ : ∀ q, yQ q ≠ xℓ := fun q ↦ by
      by_cases h : T j.succ y' ≠ τ0
      · simp only [xℓ, h, ne_eq, not_false_eq_true, ↓reduceIte]; exact hy'_notQ q
      · simp only [xℓ, h, ne_eq, ↓reduceIte]; exact hy''_notQ q
    let X : Finset ℝ := Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {xℓ}
    let δ₀ : ℝ := 1 / ((d : ℝ) + 1)
    have hδ₀_pos : 0 < δ₀ := div_pos zero_lt_one (by positivity)
    let nuP : ℝ → Fin d → ℝ := fun ε _ ↦ ε
    let nuQ : ℝ → Fin d → ℝ := fun ε _ ↦ (1 - ((d : ℝ) + 1) * ε) / (d : ℝ)
    let nuL : ℝ → ℝ := fun ε ↦ ε
    have hlam_of_mem : ∀ {ε : ℝ}, ε ∈ Set.Ioo 0 δ₀ →
        ∀ x : ↥X, 0 < (if x.1 ∈ Set.range yQ then nuQ ε ⟨0, hd_pos⟩ else ε) := by
      intro ε hε x
      split_ifs
      · dsimp [nuQ]
        refine div_pos ?_ (by positivity)
        have hlt : ((d : ℝ) + 1) * ε < 1 := (lt_div_iff₀' (by positivity)).mp hε.2
        linarith
      · exact hε.1
    have hsum_of_mem : ∀ {ε : ℝ}, ε ∈ Set.Ioo 0 δ₀ →
        (∑ x : ↥X, if x.1 ∈ Set.range yQ then nuQ ε ⟨0, hd_pos⟩ else ε) = 1 := by
      intro ε _
      rw [sum_three_parts hyP_inj hyQ_inj hPQ hPℓ hQℓ rfl]
      have hP_sum :
          (∑ p : Fin d, if yP p ∈ Set.range yQ then nuQ ε ⟨0, hd_pos⟩ else ε) =
            (d : ℝ) * ε := by
        have hterm (p : Fin d) : yP p ∉ Set.range yQ := by
          rintro ⟨q, hq⟩; exact hPQ p q hq.symm
        simp [hterm]
      have hQ_sum :
          (∑ q : Fin d, if yQ q ∈ Set.range yQ then nuQ ε ⟨0, hd_pos⟩ else ε) =
            1 - ((d : ℝ) + 1) * ε := by
        simp only [Set.mem_range_self, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, nuQ]
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        field_simp [hd_ne]
      have hℓ_notQ : xℓ ∉ Set.range yQ := by
        rintro ⟨q, hq⟩; exact hQℓ q hq
      rw [hP_sum, hQ_sum]
      simp only [hℓ_notQ, ↓reduceIte]
      ring
    let c_fam : ℝ → AnchoredConfig f T := fun ε ↦
      if hε : ε ∈ Set.Ioo 0 δ₀ then
        AnchoredConfig.trivial T hf hf1 hf2 X
          (fun x : ↥X ↦ if x.1 ∈ Set.range yQ then nuQ ε ⟨0, hd_pos⟩ else ε)
          (hlam_of_mem hε) (hsum_of_mem hε)
      else
        AnchoredConfig.trivial T hf hf1 hf2 X
          (fun _ : ↥X ↦ 1 / (X.card : ℝ))
          (fun _ ↦ div_pos zero_lt_one (Nat.cast_pos.mpr
            (Finset.card_pos.mpr ⟨xℓ, Finset.mem_union_right _ (Finset.mem_singleton_self xℓ)⟩)))
          (by
            have hcard : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
              ⟨xℓ, Finset.mem_union_right _ (Finset.mem_singleton_self xℓ)⟩)
            simp [hcard])
    refine ⟨xℓ, hxℓ_not, hPℓ, hQℓ, δ₀, c_fam, fun _ ↦ w₀, nuP, nuQ, nuL, hδ₀_pos,
      fun _ ↦ continuous_id,
      fun _ ↦ by dsimp [nuQ]; fun_prop,
      continuous_id,
      fun _ ↦ rfl,
      rfl,
      fun _ ↦ by
        dsimp [nuQ]; simp only [mul_zero, sub_zero]; exact div_pos zero_lt_one (by positivity),
      fun _ ↦ hw₀_pos,
      hw₀_pos,
      fun _ _ ↦ rfl,
      ?_,
      fun ε hε ↦ ?_⟩
    · have hnuQ_eq : ∀ q : Fin d, nuQ 0 q = nuQ0 q := fun q ↦ by simp [nuQ, nuQ0]
      simpa only [hnuQ_eq] using hxℓ_ne_τ0
    · dsimp only
      have hdiff : c_fam ε =
          AnchoredConfig.trivial T hf hf1 hf2 X
            (fun x : ↥X ↦ if x.1 ∈ Set.range yQ then nuQ ε ⟨0, hd_pos⟩ else ε)
            (hlam_of_mem hε) (hsum_of_mem hε) := by
        dsimp [c_fam]
        exact dite_eq_left hε
      refine ⟨by rw [hdiff]; rfl, ?_, ?_, ?_, ?_⟩
      · intro x
        rw [anchoredConfig_eq_w hdiff x]
        erw [AnchoredConfig.trivial_w]
      · intro p x hx
        rw [anchoredConfig_eq_nuStar hdiff x]
        erw [AnchoredConfig.trivial_nuStar]
        dsimp only
        have hnotQ : x.1 ∉ Set.range yQ := by
          rintro ⟨q, hq⟩; exact hPQ p q (hx.symm.trans hq.symm)
        simp [nuP, hnotQ]
      · intro q x hx
        rw [anchoredConfig_eq_nuStar hdiff x]
        erw [AnchoredConfig.trivial_nuStar]
        dsimp only
        have hmemQ : x.1 ∈ Set.range yQ := ⟨q, hx.symm⟩
        simp [nuQ, hmemQ]
      · intro x hx
        rw [anchoredConfig_eq_nuStar hdiff x]
        erw [AnchoredConfig.trivial_nuStar]
        dsimp only
        have hnotQ : x.1 ∉ Set.range yQ := by
          rintro ⟨q, hq⟩; exact hQℓ q (hq.trans hx)
        simp [nuL, hnotQ]

/-- **Common $n = 2d + 1$ configuration**: if every value of
`nonconstMoments T` is attained at most twice on $\mathbb{R}$, then `deriv (fLegendreDualAux f)` is
constant on $(0, \infty)$. -/
theorem deriv_fLegendreDualAux_eq_of_atMostTwo {k : ℕ} (hk : 1 ≤ k)
    {T : Fin (k + 1) → ℝ → ℝ} (hT : IsFreeMomentFamily T)
    {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f) (hf1 : deriv f 1 = 0)
    (hadapt : IsEntropyAdapted f T)
    (hfiber : ∀ V : Fin k → ℝ, ¬ ∃ x₁ x₂ x₃ : ℝ, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      nonconstMoments T x₁ = V ∧ nonconstMoments T x₂ = V ∧ nonconstMoments T x₃ = V) :
    ∀ s > 0, ∀ u > 0, deriv (fLegendreDualAux f) s = deriv (fLegendreDualAux f) u := by
  have _ := hk
  obtain ⟨_, j, hj_ne⟩ := restrictedMomentDim_and_exists_ne_of_atMostTwo hT hfiber
  have hj_not_const : ¬ ∃ c : ℝ, ∀ x ∉ finSupportUnion T, T j.succ x = c := by
    rintro ⟨c, hc⟩
    obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := hj_ne ∅ Set.finite_empty
    rw [Set.union_empty] at hy₁ hy₂
    exact hne ((hc y₁ hy₁).trans (hc y₂ hy₂).symm)
  let d : ℕ := restrictedMomentDim T
  have hd_pos : 0 < d := one_le_restrictedMomentDim hT.apply_zero
  obtain ⟨yQ, hyQ_not, eQ, hyQ_inj, heQ⟩ := exists_eval_equiv_compl_union T Set.finite_empty
  have hyQ_notB : ∀ q, yQ q ∉ finSupportUnion T := fun q ↦ by
    have h := hyQ_not q; rwa [Set.union_empty] at h
  obtain ⟨yP, hyP_not, eP, hyP_inj, heP⟩ :=
    exists_eval_equiv_compl_union T (Set.finite_range yQ)
  have hyP_notB : ∀ p, yP p ∉ finSupportUnion T := fun p ↦ fun hB ↦ hyP_not p (Or.inl hB)
  have hPQ : ∀ p q, yP p ≠ yQ q := fun p q h ↦
    hyP_not p (Or.inr ⟨q, h.symm⟩)
  obtain ⟨κ, Λ, hT_lt⟩ := exists_lt_of_eval_equiv hT.apply_zero hj_not_const hyQ_notB eQ heQ
  obtain ⟨xℓ, hxℓ_not, hPℓ, hQℓ, δ₀, c_fam, wFn, nuP, nuQ, nuL,
    hδ₀_pos, hnuP_cont, hnuQ_cont, hnuL_cont, hnuP0, hnuL0, hnuQ0,
    hwQ_pos, hwℓ_pos, hw_const, hxℓ_ne_τ0, hfam⟩ :=
    exists_anchoredFamily_atMostTwo hT hf hf1 hj_ne hyQ_inj hyP_inj hPQ hT_lt
  let X : Finset ℝ := Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {xℓ}
  have hX_notB : ∀ x ∈ X, x ∉ finSupportUnion T := fun x hx ↦ by
    simp only [X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with (⟨p, rfl⟩ | ⟨q, rfl⟩) | rfl
    · exact hyP_notB p
    · exact hyQ_notB q
    · exact hxℓ_not
  have hxP : ∀ p : Fin d, yP p ∈ X := fun p ↦ Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
  have hxQ : ∀ q : Fin d, yQ q ∈ X := fun q ↦ Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
  have hxℓ : xℓ ∈ X := Finset.mem_union_right _ (Finset.mem_singleton_self xℓ)
  let b : Module.Basis (Fin d) ℝ (restrictedMomentSpan T) :=
    Module.finBasis ℝ (restrictedMomentSpan T)
  let G : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun m q : Fin d ↦ (b m).1 ⟨yQ q, hyQ_notB q⟩
  have hG_unit : IsUnit G.det := isUnit_det_of_evalEquiv hyQ_notB eQ heQ b
  have hex_gm : ∀ m : Fin d, ∃ gm ∈ momentSpan T, restrictComplFinSupportUnion T gm = (b m).1 :=
    fun m ↦ mem_restrictedMomentSpan_iff.mp (b m).2
  choose gm hgm_mem hgm_eq using hex_gm
  -- Continuity of barycenter at `ε = 0` so `T j.succ xℓ ≠ (c_fam ε).barycenter j` for small `ε`
  let numBar : ℝ → ℝ := fun ε ↦
    (∑ p : Fin d, nuP ε p * wFn (yP p) * T j.succ (yP p)) +
    (∑ q : Fin d, nuQ ε q * wFn (yQ q) * T j.succ (yQ q)) +
    nuL ε * wFn xℓ * T j.succ xℓ
  let denBar : ℝ → ℝ := fun ε ↦
    (∑ p : Fin d, nuP ε p * wFn (yP p)) +
    (∑ q : Fin d, nuQ ε q * wFn (yQ q)) +
    nuL ε * wFn xℓ
  have hnumBar_cont : Continuous numBar := by
    have hP : ∀ p : Fin d, Continuous fun ε ↦ nuP ε p * wFn (yP p) * T j.succ (yP p) := fun p ↦
      ((hnuP_cont p).mul continuous_const).mul continuous_const
    have hQ : ∀ q : Fin d, Continuous fun ε ↦ nuQ ε q * wFn (yQ q) * T j.succ (yQ q) := fun q ↦
      ((hnuQ_cont q).mul continuous_const).mul continuous_const
    have hL : Continuous fun ε ↦ nuL ε * wFn xℓ * T j.succ xℓ :=
      (hnuL_cont.mul continuous_const).mul continuous_const
    dsimp [numBar]
    fun_prop
  have hdenBar_cont : Continuous denBar := by
    have hP : ∀ p : Fin d, Continuous fun ε ↦ nuP ε p * wFn (yP p) := fun p ↦
      (hnuP_cont p).mul continuous_const
    have hQ : ∀ q : Fin d, Continuous fun ε ↦ nuQ ε q * wFn (yQ q) := fun q ↦
      (hnuQ_cont q).mul continuous_const
    have hL : Continuous fun ε ↦ nuL ε * wFn xℓ := hnuL_cont.mul continuous_const
    dsimp [denBar]
    fun_prop
  have hdenBar0 : 0 < denBar 0 := by
    have hP0 : (∑ p : Fin d, nuP 0 p * wFn (yP p)) = 0 := by simp [hnuP0]
    have hL0 : nuL 0 * wFn xℓ = 0 := by simp [hnuL0]
    have hQ0 : 0 < ∑ q : Fin d, nuQ 0 q * wFn (yQ q) :=
      Finset.sum_pos (fun q _ ↦ mul_pos (hnuQ0 q) (hwQ_pos q)) ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    dsimp [denBar]; linarith
  have hbar_cont0 : ContinuousAt (fun ε ↦ numBar ε / denBar ε) 0 :=
    hnumBar_cont.continuousAt.div hdenBar_cont.continuousAt hdenBar0.ne'
  have hbar_val0 : numBar 0 / denBar 0 =
      (∑ q : Fin d, nuQ 0 q * wFn (yQ q) * T j.succ (yQ q)) /
        (∑ q : Fin d, nuQ 0 q * wFn (yQ q)) := by
    simp [numBar, denBar, hnuP0, hnuL0]
  have hev_bar : ∀ᶠ ε in 𝓝 (0 : ℝ), numBar ε / denBar ε ≠ T j.succ xℓ :=
    hbar_cont0 (isOpen_ne.mem_nhds (by dsimp only; rw [hbar_val0]; exact hxℓ_ne_τ0.symm))
  obtain ⟨δ₁', hδ₁'_pos, hδ₁'_ball⟩ := Metric.mem_nhds_iff.mp hev_bar
  set δ₁ : ℝ := min δ₀ δ₁'
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos hδ₁'_pos
  -- Core solver lemma for arbitrary `s > 0` and `u > 0`
  have hstep : ∀ (s u : ℝ), 0 < s → 0 < u →
      ∃ (ε : ℝ) (r : ↥(c_fam ε).X → ℝ),
        ε ∈ Set.Ioo 0 δ₁ ∧
        (c_fam ε).X = X ∧
        (c_fam ε).barycenter j ≠ T j.succ xℓ ∧
        ((c_fam ε).center hT.apply_zero).inPosMomentSet r ∧
        (∀ p : Fin d, ∀ x : ↥(c_fam ε).X, x.1 = yP p → r x = s) ∧
        (∀ x : ↥(c_fam ε).X, x.1 = xℓ → r x = u) := by
    intro s u hs hu
    let rhs : ℝ → Fin d → ℝ := fun ε m ↦
      -(∑ p : Fin d, nuP ε p * gm m (yP p) * (s - 1)) - nuL ε * gm m xℓ * (u - 1)
    have hrhs_cont : ∀ m : Fin d, Continuous fun ε ↦ rhs ε m := fun m ↦ by
      have hP : ∀ p : Fin d, Continuous fun ε ↦ nuP ε p * gm m (yP p) * (s - 1) := fun p ↦
        ((hnuP_cont p).mul continuous_const).mul continuous_const
      have hL : Continuous fun ε ↦ nuL ε * gm m xℓ * (u - 1) :=
        (hnuL_cont.mul continuous_const).mul continuous_const
      dsimp [rhs]
      fun_prop
    have hrhs0 : ∀ m : Fin d, rhs 0 m = 0 := fun m ↦ by
      simp [rhs, hnuP0, hnuL0]
    obtain ⟨ε₀, hε₀_pos, hsol_sys⟩ :=
      exists_pos_solution_perturbed_linear_system d nuQ rhs G hG_unit
        hnuQ_cont hrhs_cont hnuQ0 hrhs0
    set ε : ℝ := min δ₁ ε₀ / 2
    have hε_pos : 0 < ε := half_pos (lt_min hδ₁_pos hε₀_pos)
    have hε_lt_δ₁ : ε < δ₁ := (half_lt_self (lt_min hδ₁_pos hε₀_pos)).trans_le (min_le_left _ _)
    have hε_lt_ε₀ : ε < ε₀ := (half_lt_self (lt_min hδ₁_pos hε₀_pos)).trans_le (min_le_right _ _)
    have hε_lt_δ₀ : ε < δ₀ := hε_lt_δ₁.trans_le (min_le_left _ _)
    obtain ⟨y, hy_eq, hy_pos⟩ := hsol_sys ε ⟨hε_pos, hε_lt_ε₀⟩
    obtain ⟨hcX, hcw, hcnuP, hcnuQ, hcnuL⟩ := hfam ε ⟨hε_pos, hε_lt_δ₀⟩
    let c := c_fam ε
    let c' := c.center hT.apply_zero
    let r : ↥c'.X → ℝ := fun x ↦
      if x.1 = xℓ then u
      else if x.1 ∈ Set.range yP then s
      else 1 + ∑ q : Fin d, if x.1 = yQ q then y q else 0
    have hrP : ∀ p : Fin d, ∀ x : ↥c'.X, x.1 = yP p → r x = s := fun p x hx ↦ by
      dsimp [r]
      simp [hx, hPℓ p]
    have hrℓ : ∀ x : ↥c'.X, x.1 = xℓ → r x = u := fun x hx ↦ by
      dsimp [r]; simp [hx]
    have hrQ : ∀ q : Fin d, ∀ x : ↥c'.X, x.1 = yQ q → r x = 1 + y q := fun q x hx ↦ by
      dsimp [r]
      have hnotP : yQ q ∉ Set.range yP := by
        rintro ⟨p, hp⟩; exact hPQ p q hp
      simp only [hx, hQℓ q, ↓reduceIte, hnotP]
      congr 1
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'; simp [hyQ_inj.ne hq'.symm]
      · intro hq_mem; exact False.elim (hq_mem (Finset.mem_univ q))
    have hr_pos : ∀ x : ↥c'.X, 0 < r x := fun x ↦ by
      have hx : x.1 ∈ X := by
        dsimp only [X]
        rw [← hcX]
        exact x.2
      simp only [X, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx
      rcases hx with (⟨p, hp⟩ | ⟨q, hq⟩) | hℓ
      · rw [hrP p x hp.symm]; exact hs
      · rw [hrQ q x hq.symm]; exact hy_pos q
      · rw [hrℓ x hℓ]; exact hu
    have hr_aff : c'.inAffineMomentSet r := by
      rw [AnchoredConfig.inAffineMomentSet_iff]
      intro g hg
      have hg_orig : g ∈ finiteMomentSpan T c.X := by
        have htr := finiteMomentSpan_translateMomentFamily hT.apply_zero c.barycenter c.X
        change g ∈ finiteMomentSpan (translateMomentFamily T c.barycenter) c.X at hg
        rwa [htr] at hg
      obtain ⟨G₀, hG₀_mem, hG₀_eq⟩ := mem_finiteMomentSpan_iff_exists_mem_momentSpan.mp hg_orig
      let f₀ : restrictedMomentSpan T :=
        ⟨restrictComplFinSupportUnion T G₀,
          restrictComplFinSupportUnion_mem_restrictedMomentSpan hG₀_mem⟩
      have hf₀_exp : ∑ m : Fin d, b.repr f₀ m • b m = f₀ := b.sum_repr f₀
      have hg_lin : ∀ x : ↥c'.X, g x = ∑ m : Fin d, b.repr f₀ m * gm m x.1 := fun x ↦ by
        have hxB : x.1 ∉ finSupportUnion T :=
          hX_notB x.1 (by dsimp only [X]; rw [← hcX]; exact x.2)
        have h1 : g x = G₀ x.1 := (congr_fun hG₀_eq x).symm
        have h2 : G₀ x.1 = f₀.1 ⟨x.1, hxB⟩ := rfl
        have h3 : f₀.1 ⟨x.1, hxB⟩ = ∑ m : Fin d, b.repr f₀ m * (b m).1 ⟨x.1, hxB⟩ := by
          have := congr_fun (congr_arg Subtype.val hf₀_exp) ⟨x.1, hxB⟩
          simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul] at this
          exact this.symm
        have h4 : ∀ m : Fin d, (b m).1 ⟨x.1, hxB⟩ = gm m x.1 := fun m ↦ by
          rw [← hgm_eq m]; rfl
        simp_rw [h1, h2, h3, h4]
      have hbasis_orth : ∀ m : Fin d,
          ∑ x : ↥c'.X, c'.nuStar x * (r x - 1) * gm m x.1 = 0 := fun m ↦ by
        have hc'X : c'.X = Finset.univ.image yP ∪ Finset.univ.image yQ ∪ {xℓ} :=
          (c.center_X hT.apply_zero).trans hcX
        have hxP_c' : ∀ p : Fin d, yP p ∈ c'.X := fun p ↦ hc'X.symm ▸ hxP p
        have hxQ_c' : ∀ q : Fin d, yQ q ∈ c'.X := fun q ↦ hc'X.symm ▸ hxQ q
        have hxℓ_c' : xℓ ∈ c'.X := hc'X.symm ▸ hxℓ
        rw [sum_three_parts hyP_inj hyQ_inj hPQ hPℓ hQℓ hc'X]
        dsimp only
        have htermP :
            (∑ p : Fin d, c'.nuStar ⟨yP p, hxP_c' p⟩ * (r ⟨yP p, hxP_c' p⟩ - 1) * gm m (yP p)) =
              ∑ p : Fin d, nuP ε p * gm m (yP p) * (s - 1) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          erw [c.center_nuStar hT.apply_zero, hcnuP p _ rfl]
          rw [hrP p _ rfl]
          ring
        have htermQ :
            (∑ q : Fin d, c'.nuStar ⟨yQ q, hxQ_c' q⟩ * (r ⟨yQ q, hxQ_c' q⟩ - 1) * gm m (yQ q)) =
              ∑ q : Fin d, (nuQ ε q * G m q) * y q := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          erw [c.center_nuStar hT.apply_zero, hcnuQ q _ rfl]
          rw [hrQ q _ rfl]
          have hgm_q : gm m (yQ q) = G m q := by
            have := congr_fun (hgm_eq m) ⟨yQ q, hyQ_notB q⟩
            simpa [G] using this
          rw [hgm_q]
          ring
        have htermℓ :
            c'.nuStar ⟨xℓ, hxℓ_c'⟩ * (r ⟨xℓ, hxℓ_c'⟩ - 1) * gm m xℓ =
              nuL ε * gm m xℓ * (u - 1) := by
          erw [c.center_nuStar hT.apply_zero, hcnuL _ rfl]
          rw [hrℓ _ rfl]
          ring
        rw [htermP, htermQ, htermℓ, hy_eq m]
        dsimp [rhs]
        ring
      have hdiff : ∑ x : ↥c'.X, c'.nuStar x * (r x - 1) * g x = 0 := by
        simp_rw [hg_lin, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hpull : (∑ x : ↥c'.X, c'.nuStar x * (r x - 1) * (b.repr f₀ m * gm m x.1)) =
            b.repr f₀ m * ∑ x : ↥c'.X, c'.nuStar x * (r x - 1) * gm m x.1 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hpull, hbasis_orth m, mul_zero]
      have hsplit : (∑ x : ↥c'.X, c'.nuStar x * (r x - 1) * g x) =
          (∑ x : ↥c'.X, c'.nuStar x * r x * g x) - ∑ x : ↥c'.X, c'.nuStar x * g x := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      linarith
    have hbar_ne : c.barycenter j ≠ T j.succ xℓ := by
      have hball : ε ∈ Metric.ball (0 : ℝ) δ₁' := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact hε_lt_δ₁.trans_le (min_le_right _ _)
      have hquot_ne := hδ₁'_ball hball
      have hbar_eq : c.barycenter j = numBar ε / denBar ε := by
        rw [AnchoredConfig.barycenter_def, AnchoredConfig.totalWeight_def]
        rw [sum_three_parts hyP_inj hyQ_inj hPQ hPℓ hQℓ hcX,
          sum_three_parts hyP_inj hyQ_inj hPQ hPℓ hQℓ hcX]
        dsimp [numBar, denBar]
        congr 1
        · congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [hcnuP p _ rfl, hcw]
            · refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [hcnuQ q _ rfl, hcw]
          · rw [hcnuL _ rfl, hcw]
        · congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [hcnuP p _ rfl, hcw]
            · refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [hcnuQ q _ rfl, hcw]
          · rw [hcnuL _ rfl, hcw]
      rwa [hbar_eq]
    exact ⟨ε, r, ⟨hε_pos, hε_lt_δ₁⟩, hcX, hbar_ne,
      (AnchoredConfig.inPosMomentSet_iff c').mpr ⟨hr_aff, hr_pos⟩, hrP, hrℓ⟩
  -- Distinguish `f''(1) = 0` vs `f''(1) ≠ 0`
  by_cases hf2 : deriv (deriv f) 1 = 0
  · have hzero_all : ∀ u > 0, deriv (fLegendreDualAux f) u = 0 := by
      intro u hu
      obtain ⟨ε, r, _, hcX, hbar_ne, hr, hrP, hrℓ⟩ := hstep 1 u zero_lt_one hu
      let c := c_fam ε
      let c' := c.center hT.apply_zero
      let T' := translateMomentFamily T c.barycenter
      have hadapt' : IsEntropyAdapted f T' :=
        (isEntropyAdapted_translateMomentFamily hT.apply_zero c.barycenter).mpr hadapt
      have hrel := anchored_affine_relation (T := T') hf hf1 hT.apply_zero hadapt' c'
        (c.center_barycenter hf hT.apply_zero) hr j
      have hrel_T :
          (fun x : ↥c.X ↦ c'.w x * T' j.succ x.1 * deriv (fLegendreDualAux f) (r x)) ∈
            finiteMomentSpan T c.X := by
        have htr := finiteMomentSpan_translateMomentFamily hT.apply_zero c.barycenter c.X
        change _ ∈ finiteMomentSpan (translateMomentFamily T c.barycenter) c.X at hrel
        rwa [htr] at hrel
      have hvanish_P : ∀ p : Fin d,
          (fun x : ↥c.X ↦ c'.w x * T' j.succ x.1 * deriv (fLegendreDualAux f) (r x))
            ⟨yP p, hcX.symm ▸ hxP p⟩ = 0 := fun p ↦ by
        dsimp only
        rw [hrP p _ rfl, deriv_fLegendreDualAux hf zero_lt_one, hf2]
        ring
      have hzero_vec := eq_zero_of_mem_finiteMomentSpan_of_eval_eq_zero
        (fun x hx ↦ hX_notB x (hcX ▸ hx)) (fun p ↦ hcX.symm ▸ hxP p) eP
        (fun f' p ↦ heP f' p) hrel_T hvanish_P
      have hℓ_eq := congr_fun hzero_vec ⟨xℓ, hcX.symm ▸ hxℓ⟩
      dsimp only at hℓ_eq
      rw [hrℓ _ rfl] at hℓ_eq
      have hw_ne : c'.w ⟨xℓ, hcX.symm ▸ hxℓ⟩ ≠ 0 := (c'.w_pos hf _).ne'
      have hT'_ne : T' j.succ xℓ ≠ 0 := sub_ne_zero.mpr hbar_ne.symm
      exact (mul_eq_zero.mp hℓ_eq).resolve_left (mul_ne_zero hw_ne hT'_ne)
    intro s hs u hu
    rw [hzero_all s hs, hzero_all u hu]
  · intro s hs u hu
    obtain ⟨ε, r, hε, hcX, hbar_ne, hr, hrP, hrℓ⟩ := hstep s u hs hu
    have hε_lt_δ₀ : ε < δ₀ := hε.2.trans_le (min_le_left _ _)
    obtain ⟨_, hcw, _, _, _⟩ := hfam ε ⟨hε.1, hε_lt_δ₀⟩
    let c := c_fam ε
    let c' := c.center hT.apply_zero
    let T' := translateMomentFamily T c.barycenter
    let w₀ : ℝ := (deriv (deriv f) 1)⁻¹
    have hw'_const : ∀ x : ↥c.X, c'.w x = w₀ := fun x ↦ by
      rw [c.center_w hT.apply_zero, hcw x, hw_const hf2 x.1]
    have hadapt' : IsEntropyAdapted f T' :=
      (isEntropyAdapted_translateMomentFamily hT.apply_zero c.barycenter).mpr hadapt
    have hrel := anchored_affine_relation (T := T') hf hf1 hT.apply_zero hadapt' c'
      (c.center_barycenter hf hT.apply_zero) hr j
    have hTj'_mem : (fun x : ↥c.X ↦ T' j.succ x.1) ∈ finiteMomentSpan T' c.X :=
      restrict_mem_finiteMomentSpan (moment_mem_momentSpan T' j.succ) c.X
    let diffVec : ↥c.X → ℝ := fun x ↦
      c'.w x * T' j.succ x.1 * deriv (fLegendreDualAux f) (r x) -
        (w₀ * deriv (fLegendreDualAux f) s) * T' j.succ x.1
    have hdiff_mem : diffVec ∈ finiteMomentSpan T c.X := by
      have hmem' : diffVec ∈ finiteMomentSpan T' c.X :=
        (finiteMomentSpan T' c.X).sub_mem hrel
          ((finiteMomentSpan T' c.X).smul_mem (w₀ * deriv (fLegendreDualAux f) s) hTj'_mem)
      have htr := finiteMomentSpan_translateMomentFamily hT.apply_zero c.barycenter c.X
      change diffVec ∈ finiteMomentSpan (translateMomentFamily T c.barycenter) c.X at hmem'
      rwa [htr] at hmem'
    have hvanish_P : ∀ p : Fin d, diffVec ⟨yP p, hcX.symm ▸ hxP p⟩ = 0 := fun p ↦ by
      dsimp [diffVec]
      rw [hw'_const, hrP p _ rfl]
      ring
    have hzero_vec := eq_zero_of_mem_finiteMomentSpan_of_eval_eq_zero
      (fun x hx ↦ hX_notB x (hcX ▸ hx)) (fun p ↦ hcX.symm ▸ hxP p) eP
      (fun f' p ↦ heP f' p) hdiff_mem hvanish_P
    have hℓ_eq := congr_fun hzero_vec ⟨xℓ, hcX.symm ▸ hxℓ⟩
    dsimp [diffVec] at hℓ_eq
    rw [hw'_const, hrℓ _ rfl] at hℓ_eq
    have hfac : w₀ * T' j.succ xℓ *
        (deriv (fLegendreDualAux f) u - deriv (fLegendreDualAux f) s) = 0 := by
      linarith
    have hw₀_ne : w₀ ≠ 0 := inv_ne_zero hf2
    have hT'_ne : T' j.succ xℓ ≠ 0 := sub_ne_zero.mpr hbar_ne.symm
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hw₀_ne hT'_ne))).symm

end AtMostTwo

end Papers.arxiv_2610_21872
