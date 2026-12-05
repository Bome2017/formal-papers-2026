module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307 (v1),
   https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15307.LatentLower
public import Papers.arxiv_2604_15307.WitnessBase

/-!
# Periodic Latent Witnesses and Block-Lifted Dot-Product Reductions

Algebraic reductions for periodic single-block latent coefficient vectors `u_t` supported on a
coset `t₀ + Q \mathbb{Z}` in a `(3, 12)` affine APM code with `P = m Q`, together with explicit
modular formulas for the lifted codeword supports, kernel checks, and block-lifted dual
evaluations used in Section 7 of Kenta Kasai, *Heuristic Search for Minimum-Distance Upper-Bound
Witnesses in Quantum APM-LDPC Codes* (`arXiv:2604.15307v1`).

## Main declarations

* `Papers.arxiv_2604_15307.latentPeriodicCoeff`,
  `Papers.arxiv_2604_15307.latentPeriodicCoeff_def`,
  `Papers.arxiv_2604_15307.latentPeriodicCoeff_apply`,
  `Papers.arxiv_2604_15307.permMatrix_affine_blockLift`,
  `Papers.arxiv_2604_15307.psi_blockLift`,
  `Papers.arxiv_2604_15307.latentPeriodicCoeff_ker`:
  kernel certification for `m`-periodic latent vectors from modulo-`Q` commutation at residue `3`.
* `Papers.arxiv_2604_15307.periodicBlockSupport`,
  `Papers.arxiv_2604_15307.periodicBlockSupport_def`,
  `Papers.arxiv_2604_15307.card_periodicBlockSupport`,
  `Papers.arxiv_2604_15307.mem_periodicBlockSupport_iff`,
  `Papers.arxiv_2604_15307.hxLatOffsets`, `Papers.arxiv_2604_15307.hxLatOffsets_def`,
  `Papers.arxiv_2604_15307.hxLatOffsets_apply`,
  `Papers.arxiv_2604_15307.hzLatOffsets`, `Papers.arxiv_2604_15307.hzLatOffsets_def`,
  `Papers.arxiv_2604_15307.hzLatOffsets_apply`,
  `Papers.arxiv_2604_15307.latentPeriodicCoeff_vecMul_lat_eq_indicator`:
  exact indicator-support characterization of `u_t^{\mathsf T} \tilde{H}_X` and
  `u_t^{\mathsf T} \tilde{H}_Z` on all `12` column blocks.
* `Papers.arxiv_2604_15307.evalLatZVal`,
  `Papers.arxiv_2604_15307.latentPeriodicCoeff_vecMul_HZLat_apply`,
  `Papers.arxiv_2604_15307.evalNatLatZ`,
  `Papers.arxiv_2604_15307.zmod_inv_neg_mul_add_val`,
  `Papers.arxiv_2604_15307.evalLatZVal_quot_eq_nat`,
  `Papers.arxiv_2604_15307.dotProduct_multiBlockLift_left`:
  fast coordinatewise evaluation and multi-block-lifted dual dot-product formulas.

## Source correspondence

* Section 7 (`\label{sec:results-en}`, `ub_en.tex` lines 1382--1434 and 1609--1688):
  periodic latent search vectors `u_t = \sum_{q=0}^{m-1} e_{t + q Q}` and their lifted images
  `\lambda^{\mathsf T} \tilde{H}_X` and `\lambda^{\mathsf T} \tilde{H}_Z`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

private lemma isUnit_cast_mul {P m Q : ℕ} (hP : P = m * Q) {a : ZMod P} (ha : IsUnit a) :
    IsUnit (ZMod.cast a : ZMod Q) := by
  simpa using ha.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q))

/-- Periodic single-block latent coefficient vector supported on coset `t₀ + Q \mathbb{Z}` in
latent block row `l₀`. -/
def latentPeriodicCoeff (m Q : ℕ) {P : ℕ} (hP : P = m * Q)
    (l₀ : Fin (6 - 3)) (t₀ : Fin Q) : Fin ((6 - 3) * P) → ZMod 2 :=
  fun idx ↦
    let lr := (latentRowEquiv 6 3 P).symm idx
    if lr.1 = l₀ then blockLift hP (Pi.single t₀ 1) lr.2 else 0

/-- Defining equation for `latentPeriodicCoeff`. -/
theorem latentPeriodicCoeff_def (m Q : ℕ) {P : ℕ} (hP : P = m * Q)
    (l₀ : Fin (6 - 3)) (t₀ : Fin Q) :
    latentPeriodicCoeff m Q hP l₀ t₀ = fun idx ↦
      let lr := (latentRowEquiv 6 3 P).symm idx
      if lr.1 = l₀ then blockLift hP (Pi.single t₀ 1) lr.2 else 0 := by
  unfold latentPeriodicCoeff
  rfl

/-- Coordinate evaluation of `latentPeriodicCoeff`. -/
@[simp]
theorem latentPeriodicCoeff_apply (m Q : ℕ) {P : ℕ} (hP : P = m * Q)
    (l₀ : Fin (6 - 3)) (t₀ : Fin Q) (idx : Fin ((6 - 3) * P)) :
    latentPeriodicCoeff m Q hP l₀ t₀ idx =
      let lr := (latentRowEquiv 6 3 P).symm idx
      if lr.1 = l₀ then blockLift hP (Pi.single t₀ 1) lr.2 else 0 := by
  rw [latentPeriodicCoeff_def]

/-- Descent of an affine permutation matrix and its transpose on `blockLift`. -/
theorem permMatrix_affine_blockLift {P m Q : ℕ} [NeZero P] [NeZero Q]
    (hP : P = m * Q) (a b : ZMod P) (ha : IsUnit a) (a' b' : ZMod Q) (ha' : IsUnit a')
    (ha_eq : a' = ZMod.cast a) (hb_eq : b' = ZMod.cast b) (v : Fin Q → ZMod 2) (isT : Bool) :
    (let M := (affinePerm P a b ha).permMatrix (ZMod 2)
      if isT then Mᵀ *ᵥ blockLift hP v else M *ᵥ blockLift hP v) =
      blockLift hP (let M' := (affinePerm Q a' b' ha').permMatrix (ZMod 2)
        if isT then M'ᵀ *ᵥ v else M' *ᵥ v) := by
  subst ha_eq hb_eq
  have haCast : IsUnit (ZMod.cast a : ZMod Q) := isUnit_cast_mul hP ha
  have hcast :=
    (affinePerm_eq_iff Q (ZMod.cast a) (ZMod.cast b) ha' (ZMod.cast a) (ZMod.cast b) haCast).mpr
      ⟨rfl, rfl⟩
  cases isT
  · have h1 := affineAPM_mulVec_blockLift hP a b ha v
    rw [affineAPM_def, affineAPM_def] at h1
    simpa [← Matrix.transpose_permMatrix] using hcast ▸ h1
  · have h1 := affineAPM_transpose_mulVec_blockLift hP a b ha v
    rw [affineAPM_def, affineAPM_def] at h1
    simpa [← Matrix.transpose_permMatrix] using hcast ▸ h1

/-- Descent of the mixed product `\Psi_r` and its transpose on `blockLift`. -/
theorem psi_blockLift {M P m Q : ℕ} [NeZero M] [NeZero P] [NeZero Q]
    (A : AffineAPMFamily M P) (hP : P = m * Q) (r : ZMod M) (uBar : Fin Q → ZMod 2)
    (isT : Bool) :
    (if isT then (A.toAPMFamily.psi r)ᵀ *ᵥ blockLift hP uBar
      else A.toAPMFamily.psi r *ᵥ blockLift hP uBar) =
      blockLift hP (if isT then ((A.quotient m Q hP).toAPMFamily.psi r)ᵀ *ᵥ uBar
        else (A.quotient m Q hP).toAPMFamily.psi r *ᵥ uBar) := by
  have hF := fun u v b ↦ permMatrix_affine_blockLift hP (A.aF u : ZMod P) (A.bF u)
    (A.aF u).isUnit _ _ ((A.quotient m Q hP).aF u).isUnit
    (AffineAPMFamily.quotient_aF A m Q hP u) (AffineAPMFamily.quotient_bF A m Q hP u) v b
  have hG := fun u v b ↦ permMatrix_affine_blockLift hP (A.aG u : ZMod P) (A.bG u)
    (A.aG u).isUnit _ _ ((A.quotient m Q hP).aG u).isUnit
    (AffineAPMFamily.quotient_aG A m Q hP u) (AffineAPMFamily.quotient_bG A m Q hP u) v b
  cases isT
  · simp only [Bool.false_eq_true, ↓reduceIte, APMFamily.psi_def, Matrix.sum_mulVec, map_sum,
      Matrix.add_mulVec, map_add, ← Matrix.mulVec_mulVec, AffineAPMFamily.toAPMFamily_F,
      AffineAPMFamily.toAPMFamily_G]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hF0 := fun x ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using hF u x false
    have hGm := fun x ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using hG (r - u) x false
    rw [hGm, hF0, hF0, hGm]
  · simp only [↓reduceIte, APMFamily.psi_def, Matrix.transpose_sum, Matrix.sum_mulVec, map_sum,
      Matrix.transpose_add, Matrix.add_mulVec, map_add, Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec, AffineAPMFamily.toAPMFamily_F, AffineAPMFamily.toAPMFamily_G]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hF' := fun x ↦ by simpa only [↓reduceIte] using hF u x true
    have hG' := fun x ↦ by simpa only [↓reduceIte] using hG (r - u) x true
    rw [hF', hG', hG', hF']

private lemma latentPeriodicCoeff_ker_step {P m Q : ℕ} [NeZero P] [NeZero Q]
    (A : AffineAPMFamily 6 P) (hP : P = m * Q)
    (hpsi : ∀ r : ZMod 6, r ≠ 3 → A.toAPMFamily.psi r = 0)
    (hpsi3 : (A.quotient m Q hP).toAPMFamily.psi 3 = 0) (l₀ : Fin (6 - 3)) (t₀ : Fin Q)
    (B : Matrix (Fin (3 * P)) (Fin ((6 - 3) * P)) (ZMod 2)) (res : Fin 3 → Fin (6 - 3) → ZMod 6)
    (isT : Bool)
    (hblock : ∀ i l r s, B (activeRowEquiv 3 P (i, r)) (latentRowEquiv 6 3 P (l, s)) =
      (if isT then (A.toAPMFamily.psi (res i l))ᵀ else A.toAPMFamily.psi (res i l)) r s) :
    B *ᵥ latentPeriodicCoeff m Q hP l₀ t₀ = 0 := by
  ext row
  obtain ⟨⟨i, r⟩, rfl⟩ := (activeRowEquiv 3 P).surjective row
  change (∑ col, B (activeRowEquiv 3 P (i, r)) col * latentPeriodicCoeff m Q hP l₀ t₀ col) = 0
  rw [← (latentRowEquiv 6 3 P).sum_comp]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l₀ (fun l _ hl ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [Equiv.symm_apply_apply, hl]) (fun h ↦ False.elim (h (mem_univ _)))]
  have hsum : (∑ s : Fin P, B (activeRowEquiv 3 P (i, r)) (latentRowEquiv 6 3 P (l₀, s)) *
      latentPeriodicCoeff m Q hP l₀ t₀ (latentRowEquiv 6 3 P (l₀, s))) =
      ((if isT then (A.toAPMFamily.psi (res i l₀))ᵀ else A.toAPMFamily.psi (res i l₀)) *ᵥ
        blockLift hP (Pi.single t₀ 1)) r := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hblock i l₀ r s]
    simp only [latentPeriodicCoeff_apply, Equiv.symm_apply_apply, ↓reduceIte]
  rw [hsum]
  by_cases hd : res i l₀ = 3
  · have h0 := psi_blockLift A hP 3 (Pi.single t₀ 1) isT
    cases isT <;> {
      simp only [Bool.false_eq_true, ↓reduceIte, hpsi3, Matrix.transpose_zero, Matrix.zero_mulVec,
        map_zero] at h0
      rw [hd]
      exact congrFun h0 r }
  · cases isT <;> simp [hpsi _ hd]

/-- Periodic latent vectors satisfy the mixed-product kernel condition whenever the full family
commutes at residues `r \ne 3` and the modulo-`Q` quotient family commutes at residue `3`. -/
theorem latentPeriodicCoeff_ker (m Q : ℕ) {P : ℕ} [NeZero P] [NeZero Q]
    (A : AffineAPMFamily 6 P) (hP : P = m * Q) (isZ : Bool)
    (hcomm : ∀ r : ZMod 6, r ≠ 3 → ∀ u : ZMod 6,
      (A.aF u : ZMod P) * A.bG (r - u) + A.bF u = (A.aG (r - u) : ZMod P) * A.bF u + A.bG (r - u))
    (hq3 : ∀ u : ZMod 6, ((A.quotient m Q hP).aF u : ZMod Q) * (A.quotient m Q hP).bG (3 - u) +
        (A.quotient m Q hP).bF u = ((A.quotient m Q hP).aG (3 - u) : ZMod Q) *
        (A.quotient m Q hP).bF u + (A.quotient m Q hP).bG (3 - u))
    (l₀ : Fin (6 - 3)) (t₀ : Fin Q) :
    (let C := A.toAPMFamily.toCSSDecomposition 3 (by decide)
      if isZ then (C.HX * C.HZLat.transpose) *ᵥ latentPeriodicCoeff m Q hP l₀ t₀ = 0
      else (C.HZ * C.HXLat.transpose) *ᵥ latentPeriodicCoeff m Q hP l₀ t₀ = 0) := by
  have hpsi := fun r hr ↦ affineAPMFamily_psi_eq_zero_of_comm A r (hcomm r hr)
  have hpsi3 := affineAPMFamily_psi_eq_zero_of_comm (A.quotient m Q hP) 3 hq3
  cases isZ
  · refine latentPeriodicCoeff_ker_step A hP hpsi hpsi3 l₀ t₀ _
      (fun i l ↦ (i.val : ZMod 6) - ((3 : ZMod 6) + (l.val : ZMod 6))) true fun i l r s ↦ ?_
    simpa [Nat.cast_ofNat] using A.toAPMFamily.HZ_mul_HXLat_transpose_block 3 (by decide) i l r s
  · refine latentPeriodicCoeff_ker_step A hP hpsi hpsi3 l₀ t₀ _
      (fun i l ↦ ((3 : ZMod 6) + (l.val : ZMod 6)) - (i.val : ZMod 6)) false fun i l r s ↦ ?_
    simpa [Nat.cast_ofNat] using A.toAPMFamily.HX_mul_HZLat_transpose_block 3 (by decide) i l r s

/-- Support `\{(k, \alpha_k + q Q) : 0 \le k < 12,\, 0 \le q < m\}` determined by a block-offset
table `\alpha : \mathrm{Fin}\,12 \to \mathrm{Fin}\,Q`. -/
def periodicBlockSupport (m Q : ℕ) {P : ℕ} (hP : P = m * Q) (offsets : Fin 12 → Fin Q) :
    Finset (Fin (2 * 6 * P)) :=
  (Finset.univ : Finset (Fin 12 × Fin m)).image fun kq ↦
    finProdFinEquiv (kq.1, blockIndexEquiv hP (offsets kq.1, kq.2))

/-- Defining equation for `periodicBlockSupport`. -/
theorem periodicBlockSupport_def (m Q : ℕ) {P : ℕ} (hP : P = m * Q) (offsets : Fin 12 → Fin Q) :
    periodicBlockSupport m Q hP offsets =
      (Finset.univ : Finset (Fin 12 × Fin m)).image fun kq ↦
        finProdFinEquiv (kq.1, blockIndexEquiv hP (offsets kq.1, kq.2)) := by
  unfold periodicBlockSupport
  rfl

/-- Cardinality of a periodic block support equals `12 * m`. -/
theorem card_periodicBlockSupport (m Q : ℕ) {P : ℕ} (hP : P = m * Q)
    (offsets : Fin 12 → Fin Q) : (periodicBlockSupport m Q hP offsets).card = 12 * m := by
  rw [periodicBlockSupport_def, Finset.card_image_of_injective]
  · simp
  · intro ⟨k₁, q₁⟩ ⟨k₂, q₂⟩ h
    obtain ⟨rfl, hp⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
    exact Prod.ext rfl (Prod.mk.inj ((blockIndexEquiv hP).injective hp)).2

/-- Membership characterization for `periodicBlockSupport`. -/
@[simp]
theorem mem_periodicBlockSupport_iff (m Q : ℕ) {P : ℕ} (hP : P = m * Q)
    (offsets : Fin 12 → Fin Q) (v : Fin (2 * 6 * P)) :
    v ∈ periodicBlockSupport m Q hP offsets ↔
      ((blockIndexEquiv hP).symm (finProdFinEquiv.symm v).2).1 =
        offsets (finProdFinEquiv.symm v).1 := by
  rw [periodicBlockSupport_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, q⟩, _, rfl⟩
    simp only [Equiv.symm_apply_apply]
  · intro h
    obtain ⟨⟨k, p⟩, rfl⟩ := (finProdFinEquiv (m := 12) (n := P)).surjective v
    obtain ⟨⟨t, q⟩, rfl⟩ := (blockIndexEquiv hP).surjective p
    simp only [Equiv.symm_apply_apply] at h
    subst h
    exact ⟨(k, q), Finset.mem_univ _, rfl⟩

/-- Blockwise modulo-`Q` offsets of `(latentPeriodicCoeff ...) ᵥ* \tilde{H}_X`. -/
def hxLatOffsets {Q : ℕ} [NeZero Q] (ABar : AffineAPMFamily 6 Q)
    (l₀ : Fin (6 - 3)) (t₀ : Fin Q) (k : Fin 12) : Fin Q :=
  evalAff ABar (decide (k.val / 6 = 0))
    (((k.val % 6 : ℕ) : ZMod 6) - ((3 : ZMod 6) + (l₀.val : ZMod 6))) t₀

/-- Defining equation for `hxLatOffsets`. -/
theorem hxLatOffsets_def {Q : ℕ} [NeZero Q] (ABar : AffineAPMFamily 6 Q)
    (l₀ : Fin (6 - 3)) (t₀ : Fin Q) :
    hxLatOffsets ABar l₀ t₀ = fun k ↦ evalAff ABar (decide (k.val / 6 = 0))
      (((k.val % 6 : ℕ) : ZMod 6) - ((3 : ZMod 6) + (l₀.val : ZMod 6))) t₀ := by
  unfold hxLatOffsets
  rfl

/-- Blockwise evaluation of `hxLatOffsets`. -/
@[simp]
theorem hxLatOffsets_apply {Q : ℕ} [NeZero Q] (ABar : AffineAPMFamily 6 Q)
    (l₀ : Fin (6 - 3)) (t₀ : Fin Q) (k : Fin 12) :
    hxLatOffsets ABar l₀ t₀ k = evalAff ABar (decide (k.val / 6 = 0))
      (((k.val % 6 : ℕ) : ZMod 6) - ((3 : ZMod 6) + (l₀.val : ZMod 6))) t₀ := by
  rw [hxLatOffsets_def]

/-- Blockwise modulo-`Q` offsets of `(latentPeriodicCoeff ...) ᵥ* \tilde{H}_Z`. -/
def hzLatOffsets {Q : ℕ} [NeZero Q] (ABar : AffineAPMFamily 6 Q)
    (l₀ : Fin (6 - 3)) (t₀ : Fin Q) (k : Fin 12) : Fin Q :=
  evalAffInv ABar (decide (k.val / 6 ≠ 0))
    (((3 : ZMod 6) + (l₀.val : ZMod 6)) - ((k.val % 6 : ℕ) : ZMod 6)) t₀

/-- Defining equation for `hzLatOffsets`. -/
theorem hzLatOffsets_def {Q : ℕ} [NeZero Q] (ABar : AffineAPMFamily 6 Q)
    (l₀ : Fin (6 - 3)) (t₀ : Fin Q) :
    hzLatOffsets ABar l₀ t₀ = fun k ↦ evalAffInv ABar (decide (k.val / 6 ≠ 0))
      (((3 : ZMod 6) + (l₀.val : ZMod 6)) - ((k.val % 6 : ℕ) : ZMod 6)) t₀ := by
  unfold hzLatOffsets
  rfl

/-- Blockwise evaluation of `hzLatOffsets`. -/
@[simp]
theorem hzLatOffsets_apply {Q : ℕ} [NeZero Q] (ABar : AffineAPMFamily 6 Q)
    (l₀ : Fin (6 - 3)) (t₀ : Fin Q) (k : Fin 12) :
    hzLatOffsets ABar l₀ t₀ k = evalAffInv ABar (decide (k.val / 6 ≠ 0))
      (((3 : ZMod 6) + (l₀.val : ZMod 6)) - ((k.val % 6 : ℕ) : ZMod 6)) t₀ := by
  rw [hzLatOffsets_def]

private lemma permMatrix_mulVec_single {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (t₀ : α) :
    σ.permMatrix (ZMod 2) *ᵥ Pi.single t₀ (1 : ZMod 2) = Pi.single (σ⁻¹ t₀) 1 := by
  ext x
  simp only [Matrix.mulVec, dotProduct, permMatrix_eq_ite, Pi.single_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single t₀ (fun y _ hy ↦ by simp [hy]) (fun h ↦ False.elim (h (mem_univ _)))]
  simp only [↓reduceIte]
  by_cases h : x = σ⁻¹ t₀
  · subst h
    simp
  · have h2 : σ x ≠ t₀ := fun hσ ↦ h (by rw [← hσ]; exact (σ.symm_apply_apply x).symm)
    have h' : x ≠ σ.symm t₀ := h
    simp [h2, h']

private lemma latentPeriodicCoeff_vecMul_submatrix (m Q : ℕ) {P : ℕ}
    (hP : P = m * Q) (l₀ : Fin (6 - 3)) (t₀ : Fin Q)
    (B : Matrix (Fin (6 - 3) × Fin P) (Fin 2 × Fin 6 × Fin P) (ZMod 2))
    (offsets : Fin 12 → Fin Q)
    (hB : ∀ (b : Fin 2) (j : Fin 6) (c : Fin P),
      (∑ r : Fin P, blockLift hP (Pi.single t₀ 1) r * B (l₀, r) (b, j, c)) =
        blockLift hP (Pi.single (offsets (finProdFinEquiv (b, j))) 1) c) :
    latentPeriodicCoeff m Q hP l₀ t₀ ᵥ*
      (B.submatrix (latentRowEquiv 6 3 P).symm (colEquiv 6 P).symm) =
      indicatorVec (periodicBlockSupport m Q hP offsets) := by
  ext v
  simp only [indicatorVec_apply, mem_periodicBlockSupport_iff]
  change (∑ row : Fin ((6 - 3) * P), latentPeriodicCoeff m Q hP l₀ t₀ row *
    B ((latentRowEquiv 6 3 P).symm row) ((colEquiv 6 P).symm v)) = _
  rw [← (latentRowEquiv 6 3 P).sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply, colEquiv_symm_apply,
    latentPeriodicCoeff_apply]
  rw [Finset.sum_eq_single l₀ (fun l _ hl ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hl])
    (fun h ↦ False.elim (h (Finset.mem_univ l₀)))]
  simp only [↓reduceIte]
  rw [hB v.divNat.divNat v.divNat.modNat v.modNat, blockLift_apply,
    Pi.single_apply, show finProdFinEquiv (v.divNat.divNat, v.divNat.modNat) =
      (finProdFinEquiv.symm v).1 from Equiv.apply_symm_apply finProdFinEquiv v.divNat]
  rfl

private lemma fin2_fin6_prod_div_mod (b : Fin 2) (j : Fin 6) :
    (finProdFinEquiv (b, j)).val / 6 = b.val ∧ (finProdFinEquiv (b, j)).val % 6 = j.val := by
  fin_cases b <;> fin_cases j <;> decide

private lemma affine_blockLift_single_apply {P m Q : ℕ} [NeZero P] [NeZero Q]
    (hP : P = m * Q) (a b : ZMod P) (ha : IsUnit a) (a' b' : ZMod Q) (ha' : IsUnit a')
    (ha_eq : a' = ZMod.cast a) (hb_eq : b' = ZMod.cast b) (t₀ : Fin Q) (c : Fin P)
    (isT : Bool) :
    (let M := (affinePerm P a b ha).permMatrix (ZMod 2)
      if isT then (Mᵀ *ᵥ blockLift hP (Pi.single t₀ 1)) c
      else (M *ᵥ blockLift hP (Pi.single t₀ 1)) c) =
      blockLift hP (Pi.single (if isT then affinePerm Q a' b' ha' t₀
        else (affinePerm Q a' b' ha')⁻¹ t₀) 1) c := by
  have hl := permMatrix_affine_blockLift hP a b ha a' b' ha' ha_eq hb_eq (Pi.single t₀ 1) isT
  cases isT
  · simp only [Bool.false_eq_true, ↓reduceIte, permMatrix_mulVec_single] at hl ⊢
    exact congrFun hl c
  · simp only [↓reduceIte, Matrix.transpose_permMatrix, permMatrix_mulVec_single, inv_inv] at hl ⊢
    exact congrFun hl c

/-- Exact indicator support of `(latentPeriodicCoeff m Q hP l₀ t₀) ᵥ* \tilde{H}_X` (for
`isZ = false`) and `(latentPeriodicCoeff m Q hP l₀ t₀) ᵥ* \tilde{H}_Z` (for `isZ = true`). -/
theorem latentPeriodicCoeff_vecMul_lat_eq_indicator (m Q : ℕ) {P : ℕ} [NeZero P] [NeZero Q]
    (A : AffineAPMFamily 6 P) (hP : P = m * Q) (l₀ : Fin (6 - 3)) (t₀ : Fin Q) (isZ : Bool) :
    latentPeriodicCoeff m Q hP l₀ t₀ ᵥ*
        (if isZ then (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZLat
          else (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HXLat) =
      indicatorVec (periodicBlockSupport m Q hP
        (if isZ then hzLatOffsets (A.quotient m Q hP) l₀ t₀
          else hxLatOffsets (A.quotient m Q hP) l₀ t₀)) := by
  have hk : ((Fin.cast (Nat.add_sub_of_le (by decide : 3 ≤ 6)) (Fin.natAdd 3 l₀)).val : ZMod 6) =
      (3 : ZMod 6) + (l₀.val : ZMod 6) := by
    simp [Nat.cast_add, add_comm]
  have hStep : ∀ (isF isT : Bool) (u : ZMod 6) (c : Fin P),
      (∑ r : Fin P, blockLift hP (Pi.single t₀ 1) r *
        (if isT then (if isF then A.toAPMFamily.F u else A.toAPMFamily.G u).permMatrix (ZMod 2) r c
          else (if isF then A.toAPMFamily.F u else A.toAPMFamily.G u).permMatrix (ZMod 2) c r)) =
      blockLift hP (Pi.single (if isT then evalAff (A.quotient m Q hP) isF u t₀
        else evalAffInv (A.quotient m Q hP) isF u t₀) 1) c := fun isF isT u c ↦ by
    have hperm : (if isT then (if isF then (A.quotient m Q hP).toAPMFamily.F u
          else (A.quotient m Q hP).toAPMFamily.G u) t₀
        else (if isF then ((A.quotient m Q hP).toAPMFamily.F u)⁻¹
          else ((A.quotient m Q hP).toAPMFamily.G u)⁻¹) t₀) =
        (if isT then evalAff (A.quotient m Q hP) isF u t₀
          else evalAffInv (A.quotient m Q hP) isF u t₀) := by
      cases isT
      · simpa only [Bool.false_eq_true, ↓reduceIte] using
          affinePerm_inv_eq_evalAffInv (A.quotient m Q hP) isF u t₀
      · simpa only [↓reduceIte] using affinePerm_eq_evalAff (A.quotient m Q hP) isF u t₀
    rw [← hperm]
    let P_u := (if isF then A.toAPMFamily.F u else A.toAPMFamily.G u).permMatrix (ZMod 2)
    have hl : (∑ r : Fin P, blockLift hP (Pi.single t₀ 1) r *
        (if isT then P_u r c else P_u c r)) =
        (if isT then P_uᵀ *ᵥ blockLift hP (Pi.single t₀ 1)
          else P_u *ᵥ blockLift hP (Pi.single t₀ 1)) c := by
      cases isT <;> simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hl]
    dsimp only [P_u]
    cases isF <;> cases isT
    · simpa [AffineAPMFamily.toAPMFamily_G] using affine_blockLift_single_apply hP (A.aG u : ZMod P)
        (A.bG u) (A.aG u).isUnit _ _ ((A.quotient m Q hP).aG u).isUnit
        (AffineAPMFamily.quotient_aG A m Q hP u) (AffineAPMFamily.quotient_bG A m Q hP u) t₀ c false
    · simpa [AffineAPMFamily.toAPMFamily_G] using affine_blockLift_single_apply hP (A.aG u : ZMod P)
        (A.bG u) (A.aG u).isUnit _ _ ((A.quotient m Q hP).aG u).isUnit
        (AffineAPMFamily.quotient_aG A m Q hP u) (AffineAPMFamily.quotient_bG A m Q hP u) t₀ c true
    · simpa [AffineAPMFamily.toAPMFamily_F] using affine_blockLift_single_apply hP (A.aF u : ZMod P)
        (A.bF u) (A.aF u).isUnit _ _ ((A.quotient m Q hP).aF u).isUnit
        (AffineAPMFamily.quotient_aF A m Q hP u) (AffineAPMFamily.quotient_bF A m Q hP u) t₀ c false
    · simpa [AffineAPMFamily.toAPMFamily_F] using affine_blockLift_single_apply hP (A.aF u : ZMod P)
        (A.bF u) (A.aF u).isUnit _ _ ((A.quotient m Q hP).aF u).isUnit
        (AffineAPMFamily.quotient_aF A m Q hP u) (AffineAPMFamily.quotient_bF A m Q hP u) t₀ c true
  cases isZ
  · simp only [Bool.false_eq_true, ↓reduceIte, APMFamily.toCSSDecomposition_HXLat]
    refine latentPeriodicCoeff_vecMul_submatrix m Q hP l₀ t₀ _ _ fun b j c ↦ ?_
    simp only [hxLatOffsets_apply, (fin2_fin6_prod_div_mod b j).1,
      (fin2_fin6_prod_div_mod b j).2]
    fin_cases b
    · simp only [Fin.zero_eta, APMFamily.HXLatBlock_apply, APMFamily.HXHatBlock_zero, hk]
      simpa only [↓reduceIte, decide_true] using
        hStep true true ((j.val : ZMod 6) - ((3 : ZMod 6) + (l₀.val : ZMod 6))) c
    · simp only [Fin.mk_one, APMFamily.HXLatBlock_apply, APMFamily.HXHatBlock_one, hk,
        one_ne_zero, decide_false]
      simpa only [Bool.false_eq_true, ↓reduceIte, decide_true] using
        hStep false true ((j.val : ZMod 6) - ((3 : ZMod 6) + (l₀.val : ZMod 6))) c
  · simp only [↓reduceIte, APMFamily.toCSSDecomposition_HZLat]
    refine latentPeriodicCoeff_vecMul_submatrix m Q hP l₀ t₀ _ _ fun b j c ↦ ?_
    simp only [hzLatOffsets_apply, (fin2_fin6_prod_div_mod b j).1,
      (fin2_fin6_prod_div_mod b j).2]
    fin_cases b
    · simp only [Fin.zero_eta, APMFamily.HZLatBlock_apply, APMFamily.HZHatBlock_zero, hk,
        Matrix.transpose_apply]
      simpa only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, decide_false] using
        hStep false false (((3 : ZMod 6) + (l₀.val : ZMod 6)) - (j.val : ZMod 6)) c
    · simp only [Fin.mk_one, APMFamily.HZLatBlock_apply, APMFamily.HZHatBlock_one, hk,
        Matrix.transpose_apply, ne_eq, one_ne_zero, not_false_eq_true, decide_true]
      simpa only [Bool.false_eq_true, ↓reduceIte, decide_true] using
        hStep true false (((3 : ZMod 6) + (l₀.val : ZMod 6)) - (j.val : ZMod 6)) c

/-- Coordinate evaluation formula for `(latentPeriodicCoeff ...) ᵥ* \tilde{H}_Z`. -/
@[expose] def evalLatZVal {P Q : ℕ} [NeZero Q] (ABar : AffineAPMFamily 6 Q)
    (l₀ : Fin (6 - 3)) (t₀ : Fin Q) (v : Fin (2 * 6 * P)) : ZMod 2 :=
  if v.val % P % Q = (hzLatOffsets ABar l₀ t₀ v.divNat).val then 1 else 0

/-- Coordinatewise evaluation of `(latentPeriodicCoeff m Q hP l₀ t₀) ᵥ* \tilde{H}_Z` via
`evalLatZVal`. -/
theorem latentPeriodicCoeff_vecMul_HZLat_apply (m Q : ℕ) {P : ℕ} [NeZero P] [NeZero Q]
    (A : AffineAPMFamily 6 P) (hP : P = m * Q) (l₀ : Fin (6 - 3)) (t₀ : Fin Q)
    (v : Fin (2 * 6 * P)) :
    (latentPeriodicCoeff m Q hP l₀ t₀ ᵥ*
      (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZLat) v =
      evalLatZVal (A.quotient m Q hP) l₀ t₀ v := by
  have h1 := congrFun (latentPeriodicCoeff_vecMul_lat_eq_indicator m Q A hP l₀ t₀ true) v
  simp only [↓reduceIte, indicatorVec_apply, mem_periodicBlockSupport_iff,
    blockIndexEquiv_symm_apply] at h1
  rw [h1, evalLatZVal]
  exact if_congr Fin.ext_iff rfl rfl

/-- Natural-number evaluation of `(latentPeriodicCoeff ...) ᵥ* \tilde{H}_Z` for `(3, 12)` codes
using precomputed modular inverses `aFInv, aGInv`. -/
@[expose] def evalNatLatZ (P Q : ℕ) (bF bG aFInv aGInv : Fin 6 → ℕ) (l₀ t₀ v : ℕ) : ZMod 2 :=
  let blk := v / P
  let uf : Fin 6 := ⟨(3 + l₀ + 6 - blk % 6) % 6, Nat.mod_lt _ (by decide)⟩
  let off := if blk / 6 = 0 then (aGInv uf * (t₀ + Q - bG uf % Q)) % Q
    else (aFInv uf * (t₀ + Q - bF uf % Q)) % Q
  if v % P % Q = off then 1 else 0

/-- Natural-number evaluation of `a⁻¹ (t - b) \pmod Q` from a modular inverse witness. -/
theorem zmod_inv_neg_mul_add_val {Q : ℕ} [NeZero Q] (u : Units (ZMod Q)) (b : ZMod Q)
    (aNat aInvNat bNat : ℕ) (hinv : (aNat * aInvNat) % Q = 1 % Q)
    (hu : (u : ZMod Q) = (aNat : ZMod Q)) (hb : b = (bNat : ZMod Q)) (t : Fin Q) :
    (((u⁻¹ : Units (ZMod Q)) : ZMod Q) * (t.val : ZMod Q) +
      (-((u⁻¹ : Units (ZMod Q)) : ZMod Q) * b)).val = (aInvNat * (t.val + Q - bNat % Q)) % Q := by
  have hinv_eq : ((u⁻¹ : Units (ZMod Q)) : ZMod Q) = (aInvNat : ZMod Q) :=
    left_inv_eq_right_inv u.inv_val (by
      rw [hu, ← Nat.cast_mul, ← ZMod.natCast_mod, hinv, ZMod.natCast_mod, Nat.cast_one])
  have hlt : bNat % Q < Q := Nat.mod_lt _ (NeZero.pos Q)
  rw [hinv_eq, hb, (ZMod.natCast_mod bNat Q).symm,
    ← ZMod.val_natCast (n := Q) (aInvNat * (t.val + Q - bNat % Q))]
  congr 1
  push_cast [show bNat % Q ≤ t.val + Q by omega]
  simp
  ring

/-- Agreement between `evalLatZVal` on a quotient family and `evalNatLatZ`. -/
theorem evalLatZVal_quot_eq_nat {P m Q : ℕ} [NeZero P] [NeZero Q]
    (A : AffineAPMFamily 6 P) (hP : P = m * Q) (aF bF aG bG aFInv aGInv : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u) (hinvF : ∀ u : Fin 6, (aF u * aFInv u) % Q = 1 % Q)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % Q = 1 % Q)
    (l₀ : Fin 3) (t₀ : Fin Q) (v : Fin (2 * 6 * P)) :
    evalLatZVal (A.quotient m Q hP) l₀ t₀ v =
      evalNatLatZ P Q bF bG aFInv aGInv l₀.val t₀.val v.val := by
  let u : ZMod 6 := ((3 : ZMod 6) + (l₀.val : ZMod 6)) - ((v.divNat.val % 6 : ℕ) : ZMod 6)
  let uf : Fin 6 := ⟨u.val, ZMod.val_lt u⟩
  have huf : uf = ⟨(3 + l₀.val + 6 - v.val / P % 6) % 6, Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext
    have h1 : ((3 : ZMod 6) + (l₀.val : ZMod 6)) = (((3 + l₀.val : ℕ)) : ZMod 6) := by
      push_cast; rfl
    change u.val = _
    simp only [u, h1]
    exact zmod6_sub_nat (3 + l₀.val) (v.val / P % 6) (by omega) (Nat.mod_lt _ (by decide))
  have hu : u = (uf.val : ZMod 6) := (ZMod.natCast_zmod_val u).symm
  dsimp only [evalLatZVal, evalNatLatZ]
  rw [hzLatOffsets_apply, ← huf]
  have hv : (evalAffInv (A.quotient m Q hP) (decide (v.divNat.val / 6 ≠ 0)) u t₀).val =
      if v.val / P / 6 = 0 then (aGInv uf * (t₀.val + Q - bG uf % Q)) % Q
      else (aFInv uf * (t₀.val + Q - bF uf % Q)) % Q := by
    by_cases h0 : v.divNat.val / 6 = 0
    · simp only [h0, show v.val / P / 6 = 0 from h0, ne_eq, not_true_eq_false, decide_false,
        ↓reduceIte]
      exact zmod_inv_neg_mul_add_val ((A.quotient m Q hP).aG u) ((A.quotient m Q hP).bG u)
        (aG uf) (aGInv uf) (bG uf) (hinvG uf)
        (by rw [AffineAPMFamily.quotient_aG, zmod_cast_eq_natCast hP, hu, (hspec uf).2.2.1])
        (by rw [AffineAPMFamily.quotient_bG, zmod_cast_eq_natCast hP, hu, (hspec uf).2.2.2]) t₀
    · simp only [h0, show v.val / P / 6 ≠ 0 from h0, ne_eq, not_false_eq_true, decide_true,
        ↓reduceIte]
      exact zmod_inv_neg_mul_add_val ((A.quotient m Q hP).aF u) ((A.quotient m Q hP).bF u)
        (aF uf) (aFInv uf) (bF uf) (hinvF uf)
        (by rw [AffineAPMFamily.quotient_aF, zmod_cast_eq_natCast hP, hu, (hspec uf).1])
        (by rw [AffineAPMFamily.quotient_bF, zmod_cast_eq_natCast hP, hu, (hspec uf).2.1]) t₀
  change (if v.val % P % Q = (evalAffInv (A.quotient m Q hP)
      (decide (v.divNat.val / 6 ≠ 0)) u t₀).val then (1 : ZMod 2) else 0) = _
  rw [hv]

/-- Dual fiber compression identity for dot products with `multiBlockLift`. -/
theorem dotProduct_multiBlockLift_left (N : ℕ) {P m Q : ℕ} (hP : P = m * Q)
    (xBar : Fin (N * Q) → ZMod 2) (w : Fin (N * P) → ZMod 2) :
    dotProduct (multiBlockLift N hP xBar) w =
      dotProduct xBar (fun idx ↦ ∑ q : Fin m, w (finProdFinEquiv ((finProdFinEquiv.symm idx).1,
        blockIndexEquiv hP ((finProdFinEquiv.symm idx).2, q)))) := by
  change (∑ v : Fin (N * P), multiBlockLift N hP xBar v * w v) = _
  rw [← finProdFinEquiv.sum_comp]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ k : Fin N,
      (∑ p : Fin P, multiBlockLift N hP xBar (finProdFinEquiv (k, p)) *
        w (finProdFinEquiv (k, p))) =
      ∑ t : Fin Q, xBar (finProdFinEquiv (k, t)) *
        ∑ q : Fin m, w (finProdFinEquiv (k, blockIndexEquiv hP (t, q))) := fun k ↦ by
    rw [← (blockIndexEquiv hP).sum_comp]
    simp only [Fintype.sum_prod_type, multiBlockLift_finProdFinEquiv,
      blockLift_blockIndexEquiv, ← Finset.mul_sum]
  simp_rw [hinner]
  change _ = ∑ idx : Fin (N * Q), xBar idx * _
  rw [← finProdFinEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply]

end Papers.arxiv_2604_15307

end
