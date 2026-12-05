module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Dogon and Thomas Vidick,
   "Polynomial Hilbert-Schmidt stability of the lamplighter group",
   arXiv:2607.20135 (v1), https://arxiv.org/abs/2607.20135.
   Original paper copyright (c) 2026 Alon Dogon and Thomas Vidick, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2607_20135.HilbertSchmidt

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2607_20135.PinchingKraus

/-!
# Rounding Almost-Commuting Orthogonal Projections

Stinespring dilation and polar-decomposition rounding of $n$ orthogonal projections with
pairwise commutator normalized Hilbert–Schmidt norm at most $\varepsilon_0$ to pairwise commuting
orthogonal projections within $8 n \varepsilon_0$, following Chao–Reichardt–Sutherland–Vidick as
presented in Dogon–Vidick (`arXiv:2607.20135v1`), proved under standard Lean axioms.

## Main declarations

- `LinearMap.exists_commuting_isStarProjection_hsNorm_le`: rounding $n$ projections with pairwise
  commutator Hilbert–Schmidt norm at most $\varepsilon_0$ to pairwise commuting projections
  within $8 n \varepsilon_0$.
- `LinearMap.exists_commuting_isStarProjection_hsNorm_le_fintype`: `[Fintype ι]` indexed variant
  giving $\|Q_i - P_i\|_{\mathrm{HS}} \le 8 |\iota| \varepsilon_0$.

## Source correspondence

- `main_v1.tex` (`arXiv:2607.20135v1`):
  - Section 4, Lemma 4.1 (`\label{lem:ab-close}`, lines 663–668):
    `LinearMap.exists_commuting_isStarProjection_hsNorm_le`,
    `LinearMap.exists_commuting_isStarProjection_hsNorm_le_fintype`.
-/

public section

namespace Papers.arxiv_2607_20135

open scoped InnerProductSpace ComplexOrder ComplexConjugate

namespace LinearMap

open _root_.LinearMap

section TopSubsetAndStinespring

private lemma isStarProjection_compl' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {R : H →ₗ[ℂ] H} (hR : IsStarProjection R) :
    IsStarProjection (1 - R) := by
  rw [isStarProjection_iff, IsIdempotentElem, sub_mul, one_mul, mul_sub, mul_one,
    hR.isIdempotentElem.eq]
  exact ⟨by abel, by rw [IsSelfAdjoint, star_sub, star_one, hR.isSelfAdjoint.star_eq]⟩

private lemma compl_mul_of_isStarProjection' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {R : H →ₗ[ℂ] H} (hR : IsStarProjection R) :
    (1 - R) * R = 0 := by rw [sub_mul, one_mul, hR.isIdempotentElem.eq, sub_self]

private lemma mul_orth_sandwich' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P Q : H →ₗ[ℂ] H} (hPQ : P * Q = 0) (A B : H →ₗ[ℂ] H) : A * P * (Q * B) = 0 := by
  calc A * P * (Q * B) = A * (P * Q) * B := by simp only [mul_assoc]
    _ = 0 := by rw [hPQ, mul_zero, zero_mul]

private lemma mul_idem_sandwich' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : H →ₗ[ℂ] H} (hP : IsIdempotentElem P) (A B : H →ₗ[ℂ] H) : A * P * (P * B) = A * P * B := by
  calc A * P * (P * B) = A * (P * P) * B := by simp only [mul_assoc]
    _ = A * P * B := by rw [hP.eq]

private lemma exists_top_finset {α : Type*} [Fintype α] (lam : α → ℝ)
    {k : ℕ} (hk : k ≤ Fintype.card α) :
    ∃ T : Finset α, T.card = k ∧ ∀ a ∈ T, ∀ b ∉ T, lam b ≤ lam a := by
  classical
  induction k with
  | zero => exact ⟨∅, rfl, fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩
  | succ k ih =>
    obtain ⟨T₀, hcard₀, htop₀⟩ := ih (Nat.le_of_succ_le hk)
    have hne : (Finset.univ \ T₀).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hcard_sdiff := Finset.card_sdiff (s := T₀) (t := Finset.univ)
      rw [hemp, Finset.card_empty, Finset.card_univ, Finset.inter_univ, hcard₀] at hcard_sdiff
      omega
    obtain ⟨m, hm_mem, hm_max⟩ := (Finset.univ \ T₀).exists_max_image lam hne
    have hm_not : m ∉ T₀ := (Finset.mem_sdiff.mp hm_mem).2
    refine ⟨insert m T₀, by rw [Finset.card_insert_of_notMem hm_not, hcard₀], ?_⟩
    intro a ha b hb
    have hb_sdiff : b ∈ Finset.univ \ T₀ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun hb0 ↦ hb (Finset.mem_insert_of_mem hb0)⟩
    rcases Finset.mem_insert.mp ha with rfl | ha0
    · exact hm_max b hb_sdiff
    · exact htop₀ a ha0 b (Finset.mem_sdiff.mp hb_sdiff).2

private lemma sum_sq_le_sum_top {α : Type*} [Fintype α] {lam : α → ℝ}
    {d : ℕ} {T : Finset α} (hcard : T.card = d)
    (htop : ∀ a ∈ T, ∀ b ∉ T, lam b ≤ lam a)
    (hnn : ∀ a, 0 ≤ lam a) (hle1 : ∀ a, lam a ≤ 1) (hsum : ∑ a : α, lam a = (d : ℝ)) :
    ∑ a : α, lam a ^ 2 ≤ ∑ a ∈ T, lam a := by
  classical
  let A : ℝ := ∑ a ∈ T, (1 - lam a)
  let B : ℝ := ∑ b ∈ Finset.univ \ T, lam b
  have hpart : ∑ a ∈ T, lam a + ∑ b ∈ Finset.univ \ T, lam b = ∑ a : α, lam a := by simp
  have hAB : A = B := by
    dsimp [A, B]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]; linarith
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun a _ ↦ sub_nonneg.mpr (hle1 a)
  have hcross : A * ∑ b ∈ Finset.univ \ T, lam b ^ 2 ≤
      B * ∑ a ∈ T, lam a * (1 - lam a) := by
    dsimp [A, B]; rw [Finset.sum_mul, Finset.sum_mul]
    have hrhs : ∑ b ∈ Finset.univ \ T, lam b * ∑ a ∈ T, lam a * (1 - lam a) =
        ∑ a ∈ T, (1 - lam a) * ∑ b ∈ Finset.univ \ T, lam a * lam b := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrhs]
    refine Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b hb ↦ ?_) (sub_nonneg.mpr (hle1 a))
    rw [sq]; exact mul_le_mul_of_nonneg_right (htop a ha b (Finset.mem_sdiff.mp hb).2) (hnn b)
  have htail : ∑ b ∈ Finset.univ \ T, lam b ^ 2 ≤ ∑ a ∈ T, lam a * (1 - lam a) := by
    rcases hAnn.eq_or_lt with hA0 | hApos
    · have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn b).mp (by linarith : B = 0)
      have hsq0 : ∑ b ∈ Finset.univ \ T, lam b ^ 2 = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by rw [hb0 b hb]; ring
      rw [hsq0]; exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hnn a) (sub_nonneg.mpr (hle1 a))
    · rw [← hAB] at hcross; exact le_of_mul_le_mul_left hcross hApos
  have hpart_sq : ∑ a : α, lam a ^ 2 = ∑ a ∈ T, lam a ^ 2 + ∑ b ∈ Finset.univ \ T, lam b ^ 2 := by
    simp
  have hT_id : ∑ a ∈ T, lam a ^ 2 + ∑ a ∈ T, lam a * (1 - lam a) = ∑ a ∈ T, lam a := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  linarith

private def piLpLift {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : S → (H →ₗ[ℂ] H)) : H →ₗ[ℂ] PiLp 2 (fun _ : S ↦ H) where
  toFun x := WithLp.toLp 2 fun s ↦ V s x
  map_add' x₁ x₂ := by ext s; exact map_add (V s) x₁ x₂
  map_smul' c x := by ext s; exact map_smul (V s) c x

@[simp] private lemma piLpLift_apply {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : S → (H →ₗ[ℂ] H)) (x : H) (s : S) : (piLpLift V x).ofLp s = V s x := rfl

private lemma adjoint_piLpLift_apply {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype S] (V : S → (H →ₗ[ℂ] H)) (y : PiLp 2 (fun _ : S ↦ H)) :
    adjoint (piLpLift V) y = ∑ s : S, adjoint (V s) (y.ofLp s) := by
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [adjoint_inner_right, PiLp.inner_apply, inner_sum]
  exact Finset.sum_congr rfl fun s _ ↦ (adjoint_inner_right (V s) x (y.ofLp s)).symm

private def piLpDiag {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : S → (H →ₗ[ℂ] H)) : PiLp 2 (fun _ : S ↦ H) →ₗ[ℂ] PiLp 2 (fun _ : S ↦ H) where
  toFun y := WithLp.toLp 2 fun s ↦ A s (y.ofLp s)
  map_add' y₁ y₂ := by ext s; exact map_add (A s) (y₁.ofLp s) (y₂.ofLp s)
  map_smul' c y := by ext s; exact map_smul (A s) c (y.ofLp s)

@[simp] private lemma piLpDiag_apply {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : S → (H →ₗ[ℂ] H)) (y : PiLp 2 (fun _ : S ↦ H)) (s : S) :
    (piLpDiag A y).ofLp s = A s (y.ofLp s) := rfl

private lemma piLpDiag_mul {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : S → (H →ₗ[ℂ] H)) : piLpDiag A * piLpDiag B = piLpDiag fun s ↦ A s * B s := by
  ext y s; rfl

private lemma adjoint_piLpDiag {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype S] (A : S → (H →ₗ[ℂ] H)) :
    adjoint (piLpDiag A) = piLpDiag fun s ↦ adjoint (A s) := by
  refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun s _ ↦ (adjoint_inner_right (A s) (x.ofLp s) (y.ofLp s)).symm

private lemma isStarProjection_piLpDiag {H S : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype S] {A : S → (H →ₗ[ℂ] H)}
    (hA : ∀ s, IsStarProjection (A s)) : IsStarProjection (piLpDiag A) := by
  rw [isStarProjection_iff, IsIdempotentElem, piLpDiag_mul, IsSelfAdjoint, star_eq_adjoint,
    adjoint_piLpDiag]
  exact ⟨congr_arg piLpDiag (funext fun s ↦ (hA s).isIdempotentElem.eq),
    congr_arg piLpDiag (funext fun s ↦ by rw [← star_eq_adjoint, (hA s).isSelfAdjoint.star_eq])⟩

private lemma commute_piLpDiag {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : S → (H →ₗ[ℂ] H)} (h : ∀ s, Commute (A s) (B s)) :
    Commute (piLpDiag A) (piLpDiag B) := by
  rw [commute_iff_eq, piLpDiag_mul, piLpDiag_mul]
  exact congr_arg piLpDiag (funext fun s ↦ (h s).eq)

private lemma isPositive_sub_mul_adjoint_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {P Q : E →ₗ[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    (P - (P * Q) * adjoint (P * Q)).IsPositive := by
  have heq : P - (P * Q) * adjoint (P * Q) = adjoint ((1 - Q) ∘ₗ P) ∘ₗ ((1 - Q) ∘ₗ P) := by
    rw [adjoint_comp, ← star_eq_adjoint, ← star_eq_adjoint, ← star_eq_adjoint,
      star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq,
      (isStarProjection_compl' hQ).isSelfAdjoint.star_eq]
    simp only [← Module.End.mul_eq_comp]
    rw [mul_idem_sandwich' hQ.isIdempotentElem,
      mul_idem_sandwich' (isStarProjection_compl' hQ).isIdempotentElem,
      mul_sub, mul_one, sub_mul, hP.isIdempotentElem.eq]
  rw [heq]; exact isPositive_adjoint_comp_self _

private lemma isStarProjection_comp_adjoint_of_comp_eq_one {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {L : E →ₗ[ℂ] F} (hL : adjoint L ∘ₗ L = 1) : IsStarProjection (L ∘ₗ adjoint L) := by
  rw [isStarProjection_iff]
  refine ⟨LinearMap.ext fun y ↦ ?_,
    by rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_adjoint]⟩
  change L ((adjoint L ∘ₗ L) (adjoint L y)) = L (adjoint L y)
  rw [hL, one_apply_eq_self]

private lemma exists_stinespring_isometry_hsNorm_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [Nontrivial H] {n : ℕ} {P_ext : ℕ → (H →ₗ[ℂ] H)} {ε₀ : ℝ}
    (hP_ext : ∀ k < n, IsStarProjection (P_ext k))
    (hcomm_ext : ∀ i < n, ∀ j < n, hsNorm ⁅P_ext i, P_ext j⁆ ≤ ε₀) :
    ∃ (Q_block : (Fin n → Bool) → (H →ₗ[ℂ] H))
      (W : H →ₗ[ℂ] PiLp 2 (fun _ : Fin n → Bool ↦ H)),
      (∀ s, IsStarProjection (Q_block s)) ∧
      adjoint W ∘ₗ W = 1 ∧
      W ∘ₗ adjoint W = piLpDiag Q_block ∧
      adjoint (piLpLift (krausProd P_ext n)) ∘ₗ piLpLift (krausProd P_ext n) = 1 ∧
      (Module.finrank ℂ H : ℝ)⁻¹ *
        ∑ q, ‖(W - piLpLift (krausProd P_ext n)) (stdOrthonormalBasis ℂ H q)‖ ^ 2 ≤
          16 * (n : ℝ) ^ 2 * ε₀ ^ 2 := by
  have := FiniteDimensional.completeSpace ℂ H
  let Vn : (Fin n → Bool) → (H →ₗ[ℂ] H) := krausProd P_ext n
  have hVn_sum : ∑ s : Fin n → Bool, star (Vn s) * Vn s = 1 := sum_star_mul_self_krausProd hP_ext
  let Φ := piLpLift Vn
  have hΦ_iso : adjoint Φ ∘ₗ Φ = 1 := by
    ext x; rw [comp_apply, one_apply_eq_self]; dsimp [Φ]; rw [adjoint_piLpLift_apply]
    simpa [LinearMap.sum_apply, Module.End.mul_eq_comp, star_eq_adjoint, one_apply_eq_self] using
      congr($hVn_sum x)
  let R_big := Φ ∘ₗ adjoint Φ
  have hR_big : IsStarProjection R_big := isStarProjection_comp_adjoint_of_comp_eq_one hΦ_iso
  have hd_pos : 0 < Module.finrank ℂ H := Module.finrank_pos
  have hd_ne : (Module.finrank ℂ H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hR_big_rank : Module.finrank ℂ (_root_.LinearMap.range R_big) = Module.finrank ℂ H := by
    have hrange : _root_.LinearMap.range R_big = _root_.LinearMap.range Φ :=
      le_antisymm (by rintro _ ⟨y, rfl⟩; exact ⟨adjoint Φ y, rfl⟩)
        (by rintro _ ⟨x, rfl⟩; exact ⟨Φ x, by
          change Φ ((adjoint Φ ∘ₗ Φ) x) = Φ x; rw [hΦ_iso, one_apply_eq_self]⟩)
    have hinj : Function.Injective Φ := fun x₁ x₂ h ↦ by
      simpa [← comp_apply (adjoint Φ) Φ, hΦ_iso, one_apply_eq_self] using congr_arg (adjoint Φ) h
    rw [hrange]; exact LinearEquiv.finrank_eq (LinearEquiv.ofInjective Φ hinj).symm
  let D : (Fin n → Bool) → (H →ₗ[ℂ] H) := fun s ↦ Vn s * star (Vn s)
  have hD_pos (s : Fin n → Bool) : (D s).IsPositive := by
    rw [show D s = adjoint (adjoint (Vn s)) ∘ₗ adjoint (Vn s) by rw [adjoint_adjoint]; rfl]
    exact isPositive_adjoint_comp_self _
  have hD_sym (s : Fin n → Bool) : (D s).IsSymmetric := (hD_pos s).isSymmetric
  let b_s (s : Fin n → Bool) := (hD_sym s).eigenvectorBasis rfl
  let lam (p : (Fin n → Bool) × Fin (Module.finrank ℂ H)) : ℝ := (hD_sym p.1).eigenvalues rfl p.2
  have hlam_ev (s) (j) : D s (b_s s j) = (lam (s, j) : ℂ) • b_s s j :=
    (hD_sym s).apply_eigenvectorBasis rfl j
  have hlam_nn (a) : 0 ≤ lam a := (hD_pos a.1).nonneg_eigenvalues rfl a.2
  have hlam_le1 (a) : lam a ≤ 1 := by
    have hb1 : ‖b_s a.1 a.2‖ = 1 := (b_s a.1).orthonormal.1 a.2
    have hnormD : ‖D a.1 (b_s a.1 a.2)‖ = lam a := by
      rw [hlam_ev, norm_smul, hb1, mul_one, Complex.norm_real, Real.norm_of_nonneg (hlam_nn a)]
    let A := (Vn a.1).toContinuousLinearMap
    let B := (star (Vn a.1)).toContinuousLinearMap
    have hV1 : ‖A‖ ≤ 1 := norm_krausProd_le_one hP_ext a.1
    have hVs1 : ‖B‖ ≤ 1 := by
      dsimp [B]; rw [star_eq_adjoint, adjoint_toContinuousLinearMap,
        ContinuousLinearMap.adjoint.norm_map]; exact hV1
    have hD_op : ‖(D a.1).toContinuousLinearMap‖ ≤ 1 := by
      rw [show (D a.1).toContinuousLinearMap = A.comp B by ext; rfl]
      nlinarith [A.opNorm_comp_le B, norm_nonneg B]
    rw [← hnormD]
    exact ((D a.1).toContinuousLinearMap.le_opNorm (b_s a.1 a.2)).trans (by simpa [hb1] using hD_op)
  let eVec (a : (Fin n → Bool) × Fin (Module.finrank ℂ H)) :
      PiLp 2 (fun _ : Fin n → Bool ↦ H) :=
    WithLp.toLp 2 fun t ↦ if t = a.1 then b_s a.1 a.2 else 0
  have heVec_orth : Orthonormal ℂ eVec := by
    rw [orthonormal_iff_ite]; intro a₁ a₂; rw [PiLp.inner_apply]
    by_cases hs : a₁.1 = a₂.1
    · rw [Finset.sum_eq_single a₁.1]
      · change ⟪if a₁.1 = a₁.1 then b_s a₁.1 a₁.2 else 0,
            if a₁.1 = a₂.1 then b_s a₂.1 a₂.2 else 0⟫_ℂ = _
        simp only [↓reduceIte, hs]
        have hpair : (a₁ = a₂) ↔ (a₁.2 = a₂.2) := ⟨fun h ↦ h ▸ rfl, fun h ↦ Prod.ext hs h⟩
        simpa [hpair] using orthonormal_iff_ite.mp (b_s a₂.1).orthonormal a₁.2 a₂.2
      · intro t _ hne; change ⟪if t = a₁.1 then _ else 0, _⟫_ℂ = 0; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [show a₁ ≠ a₂ from fun h ↦ hs (congr_arg Prod.fst h), ↓reduceIte]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      change ⟪if t = a₁.1 then _ else 0, if t = a₂.1 then _ else 0⟫_ℂ = 0
      by_cases ht1 : t = a₁.1 <;> simp [ht1, hs]
  have hfinrank_big : Module.finrank ℂ (PiLp 2 (fun _ : Fin n → Bool ↦ H)) =
      Fintype.card ((Fin n → Bool) × Fin (Module.finrank ℂ H)) := by
    rw [(WithLp.linearEquiv 2 ℂ ((Fin n → Bool) → H)).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin]
  have hcard_idx : (Fintype.card ((Fin n → Bool) × Fin (Module.finrank ℂ H)) : ℝ) =
      (Fintype.card (Fin n → Bool) : ℝ) * (Module.finrank ℂ H : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hdim_cast : (Module.finrank ℂ (PiLp 2 (fun _ : Fin n → Bool ↦ H)) : ℝ) =
      (Fintype.card (Fin n → Bool) : ℝ) * (Module.finrank ℂ H : ℝ) := by
    rw [hfinrank_big, hcard_idx]
  obtain ⟨eBig, heBig⟩ := (heVec_orth.comp _ Subtype.val_injective
    ).exists_orthonormalBasis_extension_of_card_eq (s := Set.univ) hfinrank_big
  have heBig_eq (a) : eBig a = eVec a := heBig a (Set.mem_univ a)
  have hadjΦ_eBig (a) : adjoint Φ (eBig a) = adjoint (Vn a.1) (b_s a.1 a.2) := by
    rw [heBig_eq]; dsimp [Φ]; rw [adjoint_piLpLift_apply, Finset.sum_eq_single a.1]
    · change adjoint (Vn a.1) (if a.1 = a.1 then b_s a.1 a.2 else 0) = _; simp
    · intro t _ hne; change adjoint (Vn t) (if t = a.1 then _ else 0) = 0; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinner_R_big (a) : ⟪eBig a, R_big (eBig a)⟫_ℂ = (lam a : ℂ) := by
    change ⟪eBig a, Φ (adjoint Φ (eBig a))⟫_ℂ = _
    rw [← adjoint_inner_left, hadjΦ_eBig, ← adjoint_inner_right, adjoint_adjoint,
      show Vn a.1 (adjoint (Vn a.1) (b_s a.1 a.2)) = D a.1 (b_s a.1 a.2) from rfl,
      hlam_ev a.1 a.2, inner_smul_right, show ⟪b_s a.1 a.2, b_s a.1 a.2⟫_ℂ = 1 by simp, mul_one]
  have htr_R_big : LinearMap.trace ℂ _ R_big = (Module.finrank ℂ H : ℂ) := by
    rw [((LinearMap.isProj_range_iff_isIdempotentElem R_big).mpr hR_big.isIdempotentElem).trace,
      hR_big_rank]
  have hlam_sum : ∑ a, lam a = (Module.finrank ℂ H : ℝ) := by
    have htr := htr_R_big
    rw [LinearMap.trace_eq_sum_inner R_big eBig] at htr; simp_rw [hinner_R_big] at htr
    simpa [Complex.re_sum] using congr_arg Complex.re htr
  have hd_le_card : Module.finrank ℂ H ≤
      Fintype.card ((Fin n → Bool) × Fin (Module.finrank ℂ H)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  classical
  obtain ⟨T_top, hT_card, hT_top⟩ := exists_top_finset lam hd_le_card
  let Q_block : (Fin n → Bool) → (H →ₗ[ℂ] H) := fun s ↦
    (LinearMap.toMatrixOrthonormal (b_s s)).symm
      (Matrix.diagonal fun j : Fin (Module.finrank ℂ H) ↦ if (s, j) ∈ T_top then 1 else 0)
  have hQ_block_proj (s : Fin n → Bool) : IsStarProjection (Q_block s) := by
    let M : Matrix (Fin (Module.finrank ℂ H)) (Fin (Module.finrank ℂ H)) ℂ :=
      Matrix.diagonal fun j ↦ if (s, j) ∈ T_top then 1 else 0
    have hM_idem : M * M = M := by
      dsimp [M]; rw [Matrix.diagonal_mul_diagonal]
      exact congr_arg Matrix.diagonal (funext fun j ↦ by by_cases h : (s, j) ∈ T_top <;> simp [h])
    have hM_sa : IsSelfAdjoint M := by
      dsimp [M]; rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      exact congr_arg Matrix.diagonal (funext fun j ↦ by by_cases h : (s, j) ∈ T_top <;> simp [h])
    rw [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint]
    exact ⟨by dsimp [Q_block]; rw [← map_mul, hM_idem],
      by dsimp [Q_block]; rw [← map_star, hM_sa.star_eq]⟩
  have hQ_block_ev (s) (j) : Q_block s (b_s s j) = if (s, j) ∈ T_top then b_s s j else 0 := by
    let M : Matrix (Fin (Module.finrank ℂ H)) (Fin (Module.finrank ℂ H)) ℂ :=
      Matrix.diagonal fun k ↦ if (s, k) ∈ T_top then 1 else 0
    have hmat : LinearMap.toMatrix (b_s s).toBasis (b_s s).toBasis (Q_block s) = M :=
      (LinearMap.toMatrixOrthonormal (b_s s)).apply_symm_apply M
    rw [show Q_block s = Matrix.toLin (b_s s).toBasis (b_s s).toBasis M by
      rw [← hmat, Matrix.toLin_toMatrix], ← (b_s s).coe_toBasis, Matrix.toLin_self]
    simp [M, Matrix.diagonal]
  let Q_diag := piLpDiag Q_block
  have hQ_diag_proj : IsStarProjection Q_diag := isStarProjection_piLpDiag hQ_block_proj
  have hQ_diag_eBig (a) : Q_diag (eBig a) = if a ∈ T_top then eBig a else 0 := by
    rw [heBig_eq]; ext t
    change Q_block t (if t = a.1 then b_s a.1 a.2 else 0) =
      (if a ∈ T_top then eVec a else 0).ofLp t
    by_cases ht : t = a.1
    · subst ht; by_cases ha : a ∈ T_top <;> simp [eVec, hQ_block_ev, ha]
    · by_cases ha : a ∈ T_top <;> simp [eVec, ht, ha]
  have hQ_diag_rank : Module.finrank ℂ (_root_.LinearMap.range Q_diag) = Module.finrank ℂ H := by
    have hp := (LinearMap.isProj_range_iff_isIdempotentElem Q_diag).mpr
      hQ_diag_proj.isIdempotentElem
    have htr : LinearMap.trace ℂ _ Q_diag = (Module.finrank ℂ H : ℂ) := by
      rw [LinearMap.trace_eq_sum_inner Q_diag eBig]
      have hterm (a) : ⟪eBig a, Q_diag (eBig a)⟫_ℂ = if a ∈ T_top then 1 else 0 := by
        rw [hQ_diag_eBig]; split_ifs <;> simp
      simp_rw [hterm]; simp [hT_card]
    rw [hp.trace] at htr; exact Nat.cast_injective htr
  have htr_QR : (LinearMap.trace ℂ _ (Q_diag * R_big)).re = ∑ a ∈ T_top, lam a := by
    rw [LinearMap.trace_eq_sum_inner (Q_diag * R_big) eBig, Complex.re_sum]
    have hterm (a) :
        (⟪eBig a, (Q_diag * R_big) (eBig a)⟫_ℂ).re = if a ∈ T_top then lam a else 0 := by
      rw [Module.End.mul_eq_comp, comp_apply, ← adjoint_inner_left, ← star_eq_adjoint,
        hQ_diag_proj.isSelfAdjoint.star_eq, hQ_diag_eBig]
      split_ifs <;> simp [hinner_R_big]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_D_sq : ∑ s, hsNorm (D s) ^ 2 = (Module.finrank ℂ H : ℝ)⁻¹ * ∑ a, lam a ^ 2 := by
    have hterm (s) : hsNorm (D s) ^ 2 = (Module.finrank ℂ H : ℝ)⁻¹ * ∑ j, lam (s, j) ^ 2 := by
      rw [hsNorm_sq_eq_sum_norm_apply_sq (b_s s) (D s), Fintype.card_fin]
      refine congr_arg ((Module.finrank ℂ H : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [hlam_ev s j, norm_smul, (b_s s).orthonormal.1 j, mul_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    simp_rw [hterm, ← Finset.mul_sum]; rw [← Fintype.sum_prod_type']
  have hQR_op : ‖(Q_diag * R_big).toContinuousLinearMap‖ ≤ 1 := by
    let A := Q_diag.toContinuousLinearMap
    let B := R_big.toContinuousLinearMap
    rw [show (Q_diag * R_big).toContinuousLinearMap = A.comp B by ext; rfl]
    nlinarith [A.opNorm_comp_le B, norm_nonneg B,
      norm_toContinuousLinearMap_le_one_of_isStarProjection hQ_diag_proj,
      norm_toContinuousLinearMap_le_one_of_isStarProjection hR_big]
  have hQR_pos : (R_big - adjoint (Q_diag * R_big) * (Q_diag * R_big)).IsPositive := by
    rw [show adjoint (Q_diag * R_big) * (Q_diag * R_big) =
      (R_big * Q_diag) * adjoint (R_big * Q_diag) by
      simp only [← star_eq_adjoint, star_mul, hQ_diag_proj.isSelfAdjoint.star_eq,
        hR_big.isSelfAdjoint.star_eq]]
    exact isPositive_sub_mul_adjoint_mul hR_big hQ_diag_proj
  obtain ⟨V_iso, hVdV, hVVd, hV_le⟩ := exists_partialIsometry_hsNorm_le hQR_op hQ_diag_proj
    hR_big (hQ_diag_rank.trans hR_big_rank.symm)
    (isPositive_sub_mul_adjoint_mul hQ_diag_proj hR_big) hQR_pos
  have hQ_V_iso : Q_diag * V_iso = V_iso := by
    have h0 : hsNorm ((1 - Q_diag) * V_iso) ^ 2 = 0 := by
      rw [hsNorm_sq, ← star_eq_adjoint, star_mul,
        (isStarProjection_compl' hQ_diag_proj).isSelfAdjoint.star_eq,
        normTrace_mul_comm (star V_iso * (1 - Q_diag)) ((1 - Q_diag) * V_iso)]
      have hz : (1 - Q_diag) * V_iso * (star V_iso * (1 - Q_diag)) = 0 := by
        rw [star_eq_adjoint, ← mul_assoc ((1 - Q_diag) * V_iso), mul_assoc (1 - Q_diag) V_iso,
          hVVd, compl_mul_of_isStarProjection' hQ_diag_proj, zero_mul]
      rw [hz, normTrace_zero, Complex.zero_re]
    have h1 := hsNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp h0)
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h1
  have hpyth_V : hsNorm (R_big - V_iso) ^ 2 ≤ 2 * hsNorm ((1 - Q_diag) * R_big) ^ 2 := by
    let X₁ := (1 - Q_diag) * R_big
    let X₂ := Q_diag * R_big - V_iso
    have hAB : star X₁ * X₂ = 0 := by
      dsimp [X₁, X₂]; rw [star_mul, (isStarProjection_compl' hQ_diag_proj).isSelfAdjoint.star_eq,
        mul_sub, ← hQ_V_iso, mul_orth_sandwich' (compl_mul_of_isStarProjection' hQ_diag_proj),
        mul_orth_sandwich' (compl_mul_of_isStarProjection' hQ_diag_proj), sub_zero]
    have hBA : star X₂ * X₁ = 0 := by
      have h := congr_arg star hAB; rwa [star_mul, star_star, star_zero] at h
    have hX2_le : hsNorm X₂ ≤ hsNorm X₁ := hV_le.trans <| by
      have heq_rhs : adjoint (Q_diag * R_big) * (Q_diag * R_big) - R_big = -(R_big * X₁) := by
        dsimp [X₁]; rw [← star_eq_adjoint, star_mul, hQ_diag_proj.isSelfAdjoint.star_eq,
          hR_big.isSelfAdjoint.star_eq, mul_idem_sandwich' hQ_diag_proj.isIdempotentElem,
          sub_mul, one_mul, mul_sub, hR_big.isIdempotentElem.eq]; noncomm_ring
      rw [heq_rhs, hsNorm_neg]; exact hsNorm_mul_left_le_of_isStarProjection hR_big X₁
    rw [show R_big - V_iso = X₁ + X₂ by dsimp [X₁, X₂]; noncomm_ring,
      (hsNorm_orth_sum_sq hAB hBA).1]
    nlinarith [pow_le_pow_left₀ (hsNorm_nonneg _) hX2_le 2]
  have hN_hsNorm : (Fintype.card (Fin n → Bool) : ℝ) * hsNorm ((1 - Q_diag) * R_big) ^ 2 =
      1 - (Module.finrank ℂ H : ℝ)⁻¹ * (LinearMap.trace ℂ _ (Q_diag * R_big)).re := by
    have hadj_prod : adjoint ((1 - Q_diag) * R_big) * ((1 - Q_diag) * R_big) =
        R_big * (1 - Q_diag) * R_big := by
      rw [← star_eq_adjoint, star_mul, hR_big.isSelfAdjoint.star_eq,
        (isStarProjection_compl' hQ_diag_proj).isSelfAdjoint.star_eq,
        mul_idem_sandwich' (isStarProjection_compl' hQ_diag_proj).isIdempotentElem]
    have hnt_sub : normTrace (R_big * (1 - Q_diag) * R_big) =
        normTrace R_big - normTrace (Q_diag * R_big) := by
      rw [normTrace_mul_comm (R_big * (1 - Q_diag)) R_big, ← mul_assoc,
        hR_big.isIdempotentElem.eq, mul_sub, mul_one, normTrace_sub, normTrace_mul_comm R_big]
    have hcardS_ne : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hnt_R : (normTrace R_big).re =
        ((Fintype.card (Fin n → Bool) : ℝ) * (Module.finrank ℂ H : ℝ))⁻¹ *
          (Module.finrank ℂ H : ℝ) := by
      rw [normTrace_def, htr_R_big, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, hdim_cast]
    have hnt_QR : (normTrace (Q_diag * R_big)).re =
        ((Fintype.card (Fin n → Bool) : ℝ) * (Module.finrank ℂ H : ℝ))⁻¹ *
          (LinearMap.trace ℂ _ (Q_diag * R_big)).re := by
      rw [normTrace_def, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
        hdim_cast]
    rw [hsNorm_sq, hadj_prod, hnt_sub, Complex.sub_re, hnt_R, hnt_QR]; field_simp
  have hV_bound : (Fintype.card (Fin n → Bool) : ℝ) * hsNorm (R_big - V_iso) ^ 2 ≤
      16 * (n : ℝ) ^ 2 * ε₀ ^ 2 := by
    have htop_ineq : ∑ s, hsNorm (D s) ^ 2 ≤
        (Module.finrank ℂ H : ℝ)⁻¹ * (LinearMap.trace ℂ _ (Q_diag * R_big)).re := by
      rw [hsum_D_sq, htr_QR]
      exact mul_le_mul_of_nonneg_left (sum_sq_le_sum_top hT_card hT_top hlam_nn hlam_le1 hlam_sum)
        (by positivity)
    linarith [one_sub_sum_hsNorm_krausDiag_sq_le hP_ext hcomm_ext, hN_hsNorm,
      mul_le_mul_of_nonneg_left hpyth_V (Nat.cast_nonneg (Fintype.card (Fin n → Bool)))]
  let W := V_iso ∘ₗ Φ
  have hW_iso : adjoint W ∘ₗ W = 1 := by
    ext x; dsimp [W]; rw [adjoint_comp]; simp only [comp_apply, one_apply_eq_self]
    rw [show adjoint V_iso (V_iso (Φ x)) = (adjoint V_iso * V_iso) (Φ x) from rfl, hVdV,
      show R_big (Φ x) = Φ ((adjoint Φ ∘ₗ Φ) x) from rfl, hΦ_iso, one_apply_eq_self,
      show adjoint Φ (Φ x) = (adjoint Φ ∘ₗ Φ) x from rfl, hΦ_iso, one_apply_eq_self]
  have hWW_adj : W ∘ₗ adjoint W = Q_diag := by
    refine LinearMap.ext fun y ↦ ?_
    dsimp [W]; rw [adjoint_comp]; change V_iso (R_big (adjoint V_iso y)) = Q_diag y
    rw [← hVdV]; change (V_iso * (adjoint V_iso * V_iso) * adjoint V_iso) y = Q_diag y
    rw [show V_iso * (adjoint V_iso * V_iso) * adjoint V_iso =
      (V_iso * adjoint V_iso) * (V_iso * adjoint V_iso) by simp only [mul_assoc],
      hVVd, hQ_diag_proj.isIdempotentElem.eq]
  refine ⟨Q_block, W, hQ_block_proj, hW_iso, hWW_adj, hΦ_iso, ?_⟩
  let b₀ := stdOrthonormalBasis ℂ H
  let u : Fin (Module.finrank ℂ H) → PiLp 2 (fun _ : Fin n → Bool ↦ H) := fun q ↦ Φ (b₀ q)
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]; intro q₁ q₂; dsimp [u]
    rw [← adjoint_inner_left, ← comp_apply (adjoint Φ) Φ, hΦ_iso, one_apply_eq_self]
    exact orthonormal_iff_ite.mp b₀.orthonormal q₁ q₂
  let A := V_iso - R_big
  have hdiff_u (q) : (W - Φ) (stdOrthonormalBasis ℂ H q) = A (u q) := by
    rw [LinearMap.sub_apply, LinearMap.sub_apply,
      show R_big (u q) = Φ ((adjoint Φ ∘ₗ Φ) (b₀ q)) from rfl, hΦ_iso, one_apply_eq_self]; rfl
  have hbessel : ∑ q, ‖A (u q)‖ ^ 2 ≤ ∑ a, ‖adjoint A (eBig a)‖ ^ 2 := by
    have hparseval (q) : ‖A (u q)‖ ^ 2 = ∑ a, ‖⟪u q, adjoint A (eBig a)⟫_ℂ‖ ^ 2 := by
      rw [← eBig.sum_sq_norm_inner_right (A (u q))]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [← adjoint_inner_left, ← inner_conj_symm, RCLike.norm_conj]
    simp_rw [hparseval]; rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun a _ ↦ hu_orth.sum_inner_products_le (adjoint A (eBig a))
  have hA_sq : ∑ a, ‖adjoint A (eBig a)‖ ^ 2 = (Fintype.card (Fin n → Bool) : ℝ) *
      (Module.finrank ℂ H : ℝ) * hsNorm (R_big - V_iso) ^ 2 := by
    have hcard_ne : (Fintype.card ((Fin n → Bool) × Fin (Module.finrank ℂ H)) : ℝ) ≠ 0 := by
      rw [hcard_idx]; exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hd_ne
    rw [show ∑ a, ‖adjoint A (eBig a)‖ ^ 2 =
      (Fintype.card ((Fin n → Bool) × Fin (Module.finrank ℂ H)) : ℝ) * hsNorm (adjoint A) ^ 2 by
      rw [hsNorm_sq_eq_sum_norm_apply_sq eBig (adjoint A), mul_inv_cancel_left₀ hcard_ne],
      hsNorm_adjoint, hcard_idx, hsNorm_sub_comm V_iso R_big]
  change (Module.finrank ℂ H : ℝ)⁻¹ * ∑ q, ‖(W - Φ) (stdOrthonormalBasis ℂ H q)‖ ^ 2 ≤ _
  rw [Finset.sum_congr rfl fun q _ ↦ congr_arg (fun v ↦ ‖v‖ ^ 2) (hdiff_u q)]
  calc
    (Module.finrank ℂ H : ℝ)⁻¹ * ∑ q, ‖A (u q)‖ ^ 2
      ≤ (Module.finrank ℂ H : ℝ)⁻¹ * ((Fintype.card (Fin n → Bool) : ℝ) *
          (Module.finrank ℂ H : ℝ) * hsNorm (R_big - V_iso) ^ 2) :=
        mul_le_mul_of_nonneg_left (hbessel.trans_eq hA_sq) (by positivity)
    _ = (Fintype.card (Fin n → Bool) : ℝ) * hsNorm (R_big - V_iso) ^ 2 := by field_simp
    _ ≤ 16 * (n : ℝ) ^ 2 * ε₀ ^ 2 := hV_bound

/-- Rounding almost-commuting orthogonal projections in normalized Hilbert–Schmidt norm: for any
finite-dimensional complex inner product space $H$ and self-adjoint projections
$P_0, \dots, P_{n - 1}$ on $H$ satisfying $\|[P_i, P_j]\|_{\mathrm{HS}} \le \varepsilon_0$ for all
$i, j$, there exist pairwise commuting self-adjoint projections $Q_0, \dots, Q_{n - 1}$ on $H$
satisfying $\|Q_i - P_i\|_{\mathrm{HS}} \le 8 n \varepsilon_0$ for all $i$. -/
theorem exists_commuting_isStarProjection_hsNorm_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {n : ℕ} {P : Fin n → (H →ₗ[ℂ] H)} {ε₀ : ℝ}
    (hP : ∀ i, IsStarProjection (P i))
    (hcomm : ∀ i j, hsNorm ⁅P i, P j⁆ ≤ ε₀) :
    ∃ Q : Fin n → (H →ₗ[ℂ] H),
      (∀ i, IsStarProjection (Q i)) ∧
      (∀ i j, Commute (Q i) (Q j)) ∧
      ∀ i, hsNorm (Q i - P i) ≤ 8 * (n : ℝ) * ε₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have hε₀ : 0 ≤ ε₀ := by
    have h0 := hcomm ⟨0, hn⟩ ⟨0, hn⟩; rwa [Ring.lie_def, sub_self, hsNorm_zero] at h0
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · refine ⟨fun _ ↦ 0, fun _ ↦ by simp, fun _ _ ↦ Commute.zero_left _, fun i ↦ ?_⟩
    rw [Subsingleton.elim (0 - P i) (0 : H →ₗ[ℂ] H), hsNorm_zero]; positivity
  have := FiniteDimensional.completeSpace ℂ H
  let P_ext : ℕ → (H →ₗ[ℂ] H) := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else 0
  have hP_ext : ∀ k < n, IsStarProjection (P_ext k) := fun k hk ↦ by
    simp only [P_ext, hk, ↓reduceDIte]; exact hP ⟨k, hk⟩
  have hcomm_ext : ∀ i < n, ∀ j < n, hsNorm ⁅P_ext i, P_ext j⁆ ≤ ε₀ := fun i hi j hj ↦ by
    simp only [P_ext, hi, hj, ↓reduceDIte]; exact hcomm ⟨i, hi⟩ ⟨j, hj⟩
  obtain ⟨Q_block, W, hQ_block_proj, hW_iso, hWW_adj, hΦ_iso, hW_sub_Φ_sq⟩ :=
    exists_stinespring_isometry_hsNorm_sq_le hP_ext hcomm_ext
  let Vn := krausProd P_ext n
  let Φ := piLpLift Vn
  have hWW_apply (y) : W (adjoint W y) = piLpDiag Q_block y := congr($hWW_adj y)
  have hW_iso_apply (x) : adjoint W (W x) = x := congr($hW_iso x)
  have hΦ_iso_apply (x) : adjoint Φ (Φ x) = x := congr($hΦ_iso x)
  have h_iso_adj_norm {L : H →ₗ[ℂ] PiLp 2 (fun _ : Fin n → Bool ↦ H)} (hL : adjoint L ∘ₗ L = 1)
      (y : PiLp 2 (fun _ : Fin n → Bool ↦ H)) : ‖adjoint L y‖ ≤ ‖y‖ := by
    have hLL := isStarProjection_comp_adjoint_of_comp_eq_one hL
    have hnorm (x : H) : ‖L x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ (PiLp 2 (fun _ : Fin n → Bool ↦ H)),
        ← adjoint_inner_right, ← comp_apply, hL, one_apply_eq_self,
        ← @InnerProductSpace.norm_sq_eq_re_inner ℂ H]
    rw [← hnorm (adjoint L y), ← comp_apply L (adjoint L)]
    simpa [one_mul] using ((L ∘ₗ adjoint L).toContinuousLinearMap.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (norm_toContinuousLinearMap_le_one_of_isStarProjection hLL)
        (norm_nonneg y))
  let Q_coord : Fin n → _ := fun i ↦ piLpDiag fun s : Fin n → Bool ↦
    if s i then (1 : H →ₗ[ℂ] H) else 0
  let B_coord : Fin n → _ := fun i ↦ piLpDiag fun s : Fin n → Bool ↦
    if s i then (1 : H →ₗ[ℂ] H) else -1
  have hQ_coord_proj (i : Fin n) : IsStarProjection (Q_coord i) :=
    isStarProjection_piLpDiag fun s ↦ by by_cases h : s i <;> simp [h]
  have hB_coord_sa (i : Fin n) : adjoint (B_coord i) = B_coord i := by
    dsimp [B_coord]; rw [adjoint_piLpDiag]
    exact congr_arg piLpDiag (funext fun s ↦ by by_cases h : s i <;> simp [h, ← star_eq_adjoint])
  have hB_coord_norm (i : Fin n) (y : PiLp 2 (fun _ : Fin n → Bool ↦ H)) :
      ‖B_coord i y‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change ‖(if s i then (1 : H →ₗ[ℂ] H) else -1) (y.ofLp s)‖ ^ 2 = _
    by_cases h : s i <;> simp [h]
  have hQ_eq_half_B (i : Fin n) : Q_coord i = (2 : ℂ)⁻¹ • (1 + B_coord i) := by
    ext y s; change (if s i then (1 : H →ₗ[ℂ] H) else 0) (y.ofLp s) =
      (2 : ℂ)⁻¹ • (y.ofLp s + (if s i then (1 : H →ₗ[ℂ] H) else -1) (y.ofLp s))
    by_cases h : s i
    · simp only [h, ↓reduceIte, one_apply_eq_self, ← two_smul ℂ (y.ofLp s), smul_smul]; norm_num
    · simp [h]
  have hQ_comm_diag (i : Fin n) : Q_coord i * piLpDiag Q_block = piLpDiag Q_block * Q_coord i :=
    (commute_piLpDiag fun s ↦ by
      by_cases h : s i <;> simp [h, Commute.one_left, Commute.zero_left]).eq
  have hQ_coord_comm (i j : Fin n) : Q_coord i * Q_coord j = Q_coord j * Q_coord i :=
    (commute_piLpDiag fun s ↦ by
      by_cases h : s i <;> simp [h, Commute.one_left, Commute.zero_left]).eq
  let Q : Fin n → (H →ₗ[ℂ] H) := fun i ↦ adjoint W ∘ₗ Q_coord i ∘ₗ W
  have hQ_proj (i : Fin n) : IsStarProjection (Q i) := by
    rw [isStarProjection_iff, IsIdempotentElem]
    refine ⟨LinearMap.ext fun x ↦ ?_, ?_⟩
    · change adjoint W (Q_coord i (W (adjoint W (Q_coord i (W x))))) = adjoint W (Q_coord i (W x))
      rw [hWW_apply, show Q_coord i (piLpDiag Q_block (Q_coord i (W x))) =
        (Q_coord i * piLpDiag Q_block * Q_coord i) (W x) from rfl, hQ_comm_diag i, mul_assoc,
        (hQ_coord_proj i).isIdempotentElem.eq, Module.End.mul_eq_comp, comp_apply, ← hWW_apply,
        hW_iso_apply]
    · rw [IsSelfAdjoint, star_eq_adjoint]; dsimp [Q]
      rw [adjoint_comp, adjoint_comp, adjoint_adjoint, ← star_eq_adjoint,
        (hQ_coord_proj i).isSelfAdjoint.star_eq, comp_assoc]
  have hQ_comm (i j : Fin n) : Commute (Q i) (Q j) := by
    rw [commute_iff_eq]; ext x
    change adjoint W (Q_coord i (W (adjoint W (Q_coord j (W x))))) =
      adjoint W (Q_coord j (W (adjoint W (Q_coord i (W x)))))
    rw [hWW_apply, hWW_apply,
      show Q_coord i (piLpDiag Q_block (Q_coord j (W x))) =
        (Q_coord i * piLpDiag Q_block * Q_coord j) (W x) from rfl,
      show Q_coord j (piLpDiag Q_block (Q_coord i (W x))) =
        (Q_coord j * piLpDiag Q_block * Q_coord i) (W x) from rfl,
      hQ_comm_diag i, mul_assoc, hQ_coord_comm i j, ← mul_assoc, ← hQ_comm_diag j]
  refine ⟨Q, hQ_proj, hQ_comm, fun i ↦ ?_⟩
  let P_pinch : H →ₗ[ℂ] H := adjoint Φ ∘ₗ Q_coord i ∘ₗ Φ
  have hQ_sub_pinch : hsNorm (Q i - P_pinch) ≤ 4 * (n : ℝ) * ε₀ := by
    have hsplit : Q i - P_pinch = (2 : ℂ)⁻¹ •
        (adjoint (W - Φ) ∘ₗ B_coord i ∘ₗ W + adjoint Φ ∘ₗ B_coord i ∘ₗ (W - Φ)) := by
      refine LinearMap.ext fun x ↦ ?_
      change adjoint W (Q_coord i (W x)) - adjoint Φ (Q_coord i (Φ x)) =
        (2 : ℂ)⁻¹ • (adjoint (W - Φ) (B_coord i (W x)) + adjoint Φ (B_coord i ((W - Φ) x)))
      rw [hQ_eq_half_B i, map_sub]
      simp only [map_sub, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        one_apply_eq_self, map_smul, map_add, hW_iso_apply, hΦ_iso_apply, ← smul_sub]
      congr 1; abel
    have hterm_le (L : PiLp 2 (fun _ : Fin n → Bool ↦ H) →ₗ[ℂ] H) (hL : ∀ y, ‖L y‖ ≤ ‖y‖) :
        hsNorm (L ∘ₗ B_coord i ∘ₗ (W - Φ)) ≤ 4 * (n : ℝ) * ε₀ := by
      let b₀ := stdOrthonormalBasis ℂ H
      have hsq : hsNorm (L ∘ₗ B_coord i ∘ₗ (W - Φ)) ^ 2 ≤ (4 * (n : ℝ) * ε₀) ^ 2 := by
        rw [hsNorm_sq_eq_sum_norm_apply_sq b₀ (L ∘ₗ B_coord i ∘ₗ (W - Φ)), Fintype.card_fin]
        have hle_sum : ∑ q, ‖(L ∘ₗ B_coord i ∘ₗ (W - Φ)) (b₀ q)‖ ^ 2 ≤
            ∑ q, ‖(W - Φ) (b₀ q)‖ ^ 2 :=
          Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((hL _).trans_eq (hB_coord_norm i _)) 2
        exact (mul_le_mul_of_nonneg_left hle_sum (by positivity)).trans
          (hW_sub_Φ_sq.trans_eq (by ring))
      exact le_of_sq_le_sq hsq (by positivity)
    have ht1 : hsNorm (adjoint (W - Φ) ∘ₗ B_coord i ∘ₗ W) ≤ 4 * (n : ℝ) * ε₀ := by
      rw [← hsNorm_adjoint (adjoint (W - Φ) ∘ₗ B_coord i ∘ₗ W), adjoint_comp, adjoint_comp,
        adjoint_adjoint, hB_coord_sa i, comp_assoc]
      exact hterm_le (adjoint W) (h_iso_adj_norm hW_iso)
    have ht2 : hsNorm (adjoint Φ ∘ₗ B_coord i ∘ₗ (W - Φ)) ≤ 4 * (n : ℝ) * ε₀ :=
      hterm_le (adjoint Φ) (h_iso_adj_norm hΦ_iso)
    rw [hsplit, hsNorm_smul, show ‖(2 : ℂ)⁻¹‖ = (1 / 2 : ℝ) by norm_num]
    linarith [hsNorm_add_le (adjoint (W - Φ) ∘ₗ B_coord i ∘ₗ W)
      (adjoint Φ ∘ₗ B_coord i ∘ₗ (W - Φ))]
  have hpinch_eq : P_pinch = pinchList (List.ofFn fun k : Fin i.1 ↦ P_ext k.1) (P i) := by
    have h1 : P_pinch = ∑ s : Fin n → Bool, (if s i then star (Vn s) * Vn s else 0) := by
      ext x; rw [show P_pinch x = adjoint Φ (Q_coord i (Φ x)) from rfl]
      dsimp [Φ]; rw [adjoint_piLpLift_apply, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change adjoint (Vn s) ((if s i then (1 : H →ₗ[ℂ] H) else 0) (Vn s x)) = _
      by_cases h : s i <;> simp [h, star_eq_adjoint, Module.End.mul_eq_comp]
    rw [h1, sum_if_coord_star_mul_self_krausProd hP_ext i,
      show P_ext i.1 = P i by simp [P_ext, i.2]]
  have hpinch_sub_P : hsNorm (P_pinch - P i) ≤ (n : ℝ) * ε₀ := by
    rw [hsNorm_sub_comm, hpinch_eq]
    let L := List.ofFn fun k : Fin i.1 ↦ P_ext k.1
    have hL : ∀ R ∈ L, IsStarProjection R := by
      intro R hR; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hR; exact hP_ext k.1 (k.2.trans i.2)
    have hle1 := hsNorm_sub_pinchList_le hL (P i)
    have hmap : (L.map fun R ↦ hsNorm ⁅R, P i⁆).sum =
        ∑ k : Fin i.1, hsNorm ⁅P ⟨k.1, k.2.trans i.2⟩, P i⁆ := by
      simp only [L, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [P_ext, k.2.trans i.2]
    rw [hmap] at hle1
    exact hle1.trans <| (Finset.sum_le_sum fun k _ ↦ hcomm ⟨k.1, k.2.trans i.2⟩ i).trans <| by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.2.le) hε₀
  calc
    hsNorm (Q i - P i)
      ≤ hsNorm (Q i - P_pinch) + hsNorm (P_pinch - P i) := hsNorm_sub_le_add _ _ _
    _ ≤ 4 * (n : ℝ) * ε₀ + (n : ℝ) * ε₀ := add_le_add hQ_sub_pinch hpinch_sub_P
    _ ≤ 8 * (n : ℝ) * ε₀ := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hε₀]

/-- Finite-index version of `LinearMap.exists_commuting_isStarProjection_hsNorm_le`: for any
`[Fintype ι]` family of self-adjoint projections $P_i$ on $H$ with
$\|[P_i, P_j]\|_{\mathrm{HS}} \le \varepsilon_0$, there exist pairwise commuting self-adjoint
projections $Q_i$ on $H$ satisfying $\|Q_i - P_i\|_{\mathrm{HS}} \le 8 |\iota| \varepsilon_0$. -/
theorem exists_commuting_isStarProjection_hsNorm_le_fintype
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [Fintype ι] {P : ι → (H →ₗ[ℂ] H)} {ε₀ : ℝ}
    (hP : ∀ i, IsStarProjection (P i))
    (hcomm : ∀ i j, hsNorm ⁅P i, P j⁆ ≤ ε₀) :
    ∃ Q : ι → (H →ₗ[ℂ] H),
      (∀ i, IsStarProjection (Q i)) ∧
      (∀ i j, Commute (Q i) (Q j)) ∧
      ∀ i, hsNorm (Q i - P i) ≤ 8 * (Fintype.card ι : ℝ) * ε₀ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨Q', hQ'_proj, hQ'_comm, hQ'_le⟩ :=
    exists_commuting_isStarProjection_hsNorm_le (P := fun k ↦ P (e.symm k))
      (fun k ↦ hP (e.symm k)) (fun k₁ k₂ ↦ hcomm (e.symm k₁) (e.symm k₂))
  refine ⟨fun i ↦ Q' (e i), fun i ↦ hQ'_proj (e i), fun i j ↦ hQ'_comm (e i) (e j), fun i ↦ ?_⟩
  simpa [e.symm_apply_apply] using hQ'_le (e i)

end TopSubsetAndStinespring

end LinearMap

end Papers.arxiv_2607_20135
