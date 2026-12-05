module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. S. Shikakhwa, "The Vector and Canonical
   Components of the Momentum Operator in 3D Euclidean Space Spanned by General Curvilinear
   Coordinates", arXiv:2606.24572 (v1), https://arxiv.org/abs/2606.24572, DOI:
   https://doi.org/10.1088/1361-6404/ae68c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24572.Operators

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Quantum Momentum in General Curvilinear Coordinates

Formalization of Sections 3.1–3.3 and Appendix A.2 of `arXiv:2606.24572v1`: covariant expansion of
the position vector, integration by parts and Hermiticity of $\vec{p}$, $\vec{p}_a^{\,H}$, and
$p_a^H$, derivation via the Heisenberg equation of motion, Christoffel expansions, symmetrized
expressions, and projections. Commutation relations (Section 3.4) appear in
`Papers.arxiv-2606.24572.GeneralCurvilinearCommutators`.

## Source correspondence

* `pedagogical_momentum_GCC_arxiv.tex` (`arXiv:2606.24572v1`): Sections 3.1--3.3 and Appendix A.2,
  including Eqs. (`not hermitian`), (`not hermitian 2`), (`zero identity`), (`CS identities`),
  (`eq:motion`), (`vector p hermitian`), (`weird p`), (`p_1 hermitian`), (`symmetric vector p_a`),
  (`P_a Hermitian`), (`symmetric gradient`), (`appendix result`), and (`p on psi`).

## Formalization Notes

Compiled errata in Sections 3.1–3.3 and Appendix A.2 (the missing mass factor in the Heisenberg
equation of motion, general non-vanishing of $\Gamma^i_{ii}$, the missing factor $1/2$ in the
expanded action of $\vec{p}_b^{\,H}$, and the omitted Kronecker delta and Christoffel correction
in the contraction $\vec{u}_a \cdot \vec{p}_b^{\,H}\Psi$ and the fixed-index Appendix A.2
projection) are documented in `README.md#formalization-notes`.
-/

public section

open scoped Matrix InnerProductSpace Topology ContDiff
open MeasureTheory PaperLib

namespace Papers.arxiv_2606_24572

section RegularityAndCalculus

variable {D : ℕ}

/-- Componentwise relation between `TauCeti.coordinateDeriv [i]` and
`Curvilinear.partialDeriv i`. -/
theorem coordDeriv_apply_eq_partialDeriv
    {u : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hu : DifferentiableAt ℝ u q) (i m : Fin D) :
    TauCeti.coordinateDeriv [i] u q m = Curvilinear.partialDeriv i (fun y ↦ u y m) q := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, Curvilinear.partialDeriv_eq_fderiv]
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
    ((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp q hu.hasFDerivAt).fderiv).symm

/-- Product rule for a real function times a complex function under `TauCeti.coordinateDeriv`. -/
theorem coordinateDeriv_ofReal_mul {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → ℂ} {q : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ (f y : ℂ) * g y) q =
      (Curvilinear.partialDeriv i f q : ℂ) * g q +
        (f q : ℂ) * TauCeti.coordinateDeriv [i] g q := by
  have hfc : DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) q :=
    Complex.ofRealCLM.differentiableAt.comp q hf
  rw [coordinateDeriv_mul_complex hfc hg i, coordinateDeriv_ofReal hf i]

private lemma contDiffAt_matrix_det {M : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ}
    {q : EuclideanSpace ℝ (Fin D)} {m : WithTop ℕ∞}
    (hM : ∀ i j, ContDiffAt ℝ m (fun y ↦ M y i j) q) :
    ContDiffAt ℝ m (fun y ↦ (M y).det) q := by
  have hprod : ∀ (s : Finset (Fin D)) (σ : Equiv.Perm (Fin D)),
      ContDiffAt ℝ m (fun y ↦ ∏ i ∈ s, M y (σ i) i) q := fun s σ ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [contDiffAt_const]
    | @insert i s hi ih => simp_rw [Finset.prod_insert hi]; exact (hM (σ i) i).mul ih
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (hprod Finset.univ σ)

/-- `C^{m+1}` scalar regularity passes to `C^m` for `Curvilinear.partialDeriv i`. -/
theorem contDiffAt_partialDeriv {m : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {q : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ (m + 1 : ℕ) f q) (i : Fin D) :
    ContDiffAt ℝ m (Curvilinear.partialDeriv i f) q :=
  (show Curvilinear.partialDeriv i f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) from
    funext (Curvilinear.partialDeriv_eq_fderiv i f)) ▸
    (hf.fderiv_right (m := (m : WithTop ℕ∞)) le_rfl).clm_apply contDiffAt_const

/-- `C^{m+1}` coordinate maps have `C^m` Jacobian determinant. -/
theorem contDiffAt_jacobianDet {m : ℕ} {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ (m + 1 : ℕ) Φ q) :
    ContDiffAt ℝ m (Curvilinear.jacobianDet Φ) q := by
  rw [show Curvilinear.jacobianDet Φ = fun y ↦ (Curvilinear.jacobianMatrix Φ y).det from
    funext (Curvilinear.jacobianDet_eq_det Φ)]
  refine contDiffAt_matrix_det fun i j ↦ ?_
  rw [show (fun y ↦ Curvilinear.jacobianMatrix Φ y i j) =
    Curvilinear.partialDeriv j (fun y ↦ Φ y i) from
      funext fun y ↦ Curvilinear.jacobianMatrix_apply Φ y i j]
  exact contDiffAt_partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp q hΦ) j

/-- `C^{m+1}` regular coordinate maps have `C^m` volume factor `√g`. -/
theorem contDiffAt_volumeFactor {m : ℕ} {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ (m + 1 : ℕ) Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) : ContDiffAt ℝ m (Curvilinear.volumeFactor Φ) q := by
  have hΦ1 : ContDiffAt ℝ 1 Φ q := hΦ.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hΦ_ev := (hΦ1.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hdet := contDiffAt_jacobianDet hΦ
  rcases lt_or_gt_of_ne hJ with h | h
  · exact hdet.neg.congr_of_eventuallyEq <| (hΦ_ev.and (hdet.continuousAt.eventually
      (isOpen_Iio.mem_nhds h))).mono fun _ hy ↦ by
        rw [Curvilinear.volumeFactor_eq_abs hy.1, abs_of_neg hy.2]
  · exact hdet.congr_of_eventuallyEq <| (hΦ_ev.and (hdet.continuousAt.eventually
      (isOpen_Ioi.mem_nhds h))).mono fun _ hy ↦ by
        rw [Curvilinear.volumeFactor_eq_abs hy.1, abs_of_pos hy.2]

/-- `C^{m+1}` regular coordinate maps have `C^m` inverse metric matrix entries `g^{ab}`. -/
theorem contDiffAt_invMetricMatrix_entry {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ (m + 1 : ℕ) Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (a b : Fin D) :
    ContDiffAt ℝ m (fun y ↦ Curvilinear.invMetricMatrix Φ y a b) q := by
  have hΦ1 : ContDiffAt ℝ 1 Φ q := hΦ.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hmg : ∀ c d, ContDiffAt ℝ m (fun y ↦ Curvilinear.metricMatrix Φ y c d) q := fun c d ↦ by
    simp_rw [Curvilinear.metricMatrix_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact ContDiffAt.sum fun k _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp q
      (Curvilinear.contDiffAt_covariantBasis hΦ d)).mul ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
        |>.contDiffAt.comp q (Curvilinear.contDiffAt_covariantBasis hΦ c))
  have hdet : ContDiffAt ℝ m (Curvilinear.metricDet Φ) q :=
    ((contDiffAt_jacobianDet hΦ).mul (contDiffAt_jacobianDet hΦ)).congr_of_eventuallyEq <|
      ((hΦ1.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)).mono
        fun _ hy ↦ by rw [Curvilinear.metricDet_eq_sq hy, sq]
  have hadj : ContDiffAt ℝ m (fun y ↦ (Curvilinear.metricMatrix Φ y).adjugate a b) q := by
    simp_rw [Matrix.adjugate_apply]; refine contDiffAt_matrix_det fun i j ↦ ?_
    by_cases hi : i = b <;> simp only [Matrix.updateRow_apply, hi, ↓reduceIte]
    exacts [contDiffAt_const, hmg i j]
  rw [show (fun y ↦ Curvilinear.invMetricMatrix Φ y a b) = fun y ↦ (Curvilinear.metricDet Φ y)⁻¹ *
      (Curvilinear.metricMatrix Φ y).adjugate a b from funext fun y ↦ by
    rw [Curvilinear.invMetricMatrix_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Curvilinear.metricDet_def, Ring.inverse_eq_inv]]
  exact (hdet.inv (Curvilinear.metricDet_pos (hΦ1.differentiableAt (by norm_num)) hJ).ne').mul
    hadj

/-- `C^{m+1}` regular coordinate maps have `C^m` contravariant basis vectors `u^a`. -/
theorem contDiffAt_contravariantBasis {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ (m + 1 : ℕ) Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (a : Fin D) :
    ContDiffAt ℝ m (Curvilinear.contravariantBasis Φ a) q :=
  (show Curvilinear.contravariantBasis Φ a = fun y ↦ ∑ b : Fin D,
      Curvilinear.invMetricMatrix Φ y a b • Curvilinear.covariantBasis Φ b y from
    funext (Curvilinear.contravariantBasis_def Φ a)) ▸ ContDiffAt.sum fun b _ ↦
    (contDiffAt_invMetricMatrix_entry hΦ hJ a b).smul (Curvilinear.contDiffAt_covariantBasis hΦ b)

end RegularityAndCalculus

section Helpers

private abbrev Euc (D : ℕ) := EuclideanSpace ℝ (Fin D)
private abbrev EucC (D : ℕ) := EuclideanSpace ℂ (Fin D)
variable {D : ℕ}

private lemma contra_apply_eq_sum (Φ : Euc D → Euc D) (i : Fin D) (y : Euc D) (m : Fin D) :
    Curvilinear.contravariantBasis Φ i y m =
      ∑ j, Curvilinear.invMetricMatrix Φ y i j * Curvilinear.covariantBasis Φ j y m := by
  rw [Curvilinear.contravariantBasis_def]
  exact ((congrArg (fun g : Fin D → ℝ ↦ g m)
    (map_sum (EuclideanSpace.equiv (Fin D) ℝ).toLinearMap (fun j ↦
      Curvilinear.invMetricMatrix Φ y i j • Curvilinear.covariantBasis Φ j y) Finset.univ)).trans
    (Finset.sum_apply m Finset.univ _)).trans (by simp [smul_eq_mul])

private lemma sum_ite_left_eq {α : Type*} [AddCommMonoid α] (a : Fin D) (f : Fin D → α) :
    ∑ k : Fin D, (if a = k then f k else 0) = f a := by
  rw [Finset.sum_eq_single a] <;> simp +contextual [eq_comm]

private lemma partialDeriv_vol_smul_contra {Φ : Euc D → Euc D} {q : Euc D}
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (a i : Fin D) :
    TauCeti.coordinateDeriv [i] (fun y ↦ Curvilinear.volumeFactor Φ y •
        Curvilinear.contravariantBasis Φ a y) q = Curvilinear.partialDeriv i
      (Curvilinear.volumeFactor Φ) q • Curvilinear.contravariantBasis Φ a q +
      Curvilinear.volumeFactor Φ q •
        TauCeti.coordinateDeriv [i] (Curvilinear.contravariantBasis Φ a) q := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hev := congrArg (fun L : Euc D →L[ℝ] Euc D ↦ L (EuclideanSpace.single i 1))
    (((contDiffAt_volumeFactor (m := 1) hΦ hJ).differentiableAt (by norm_num)).hasFDerivAt.smul
      (Curvilinear.differentiableAt_contravariantBasis hΦ hJ a).hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ Curvilinear.volumeFactor Φ y •
    Curvilinear.contravariantBasis Φ a y) q (EuclideanSpace.single i 1) = _ at hev
  rw [hev, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, add_comm,
    Curvilinear.partialDeriv_eq_fderiv, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

private lemma contOn_cd1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Euc D)}
    (hU : IsOpen U) {f : Euc D → E} (hf : ContDiffOn ℝ 1 f U) (a : Fin D) :
    ContinuousOn (TauCeti.coordinateDeriv [a] f) U :=
  (show TauCeti.coordinateDeriv [a] f = fun z ↦ fderiv ℝ f z (EuclideanSpace.single a 1) from
    funext fun z ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]) ▸
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

private lemma contOn_naiveScalar (hbar : ℝ) {U : Set (Euc D)} (hU : IsOpen U) (a : Fin D)
    {ψ : Euc D → ℂ} (hψ : ContDiffOn ℝ 1 ψ U) : ContinuousOn (naiveScalarMom hbar a ψ) U :=
  (funext (naiveScalarMom_def hbar a ψ)) ▸ continuousOn_const.mul (contOn_cd1 hU hψ a)

section DomainReg
variable {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
  {U : Set (EuclideanSpace ℝ (Fin D))} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U)
  (hJ : ∀ y ∈ U, Curvilinear.jacobianDet Φ y ≠ 0)
include hU hΦ hJ

private lemma cdOn_vol : ContDiffOn ℝ 1 (Curvilinear.volumeFactor Φ) U := hU.contDiffOn_iff.mpr
  fun y hy ↦ contDiffAt_volumeFactor (m := 1) (hΦ.contDiffAt (hU.mem_nhds hy)) (hJ y hy)

private lemma cdOn_contra (a : Fin D) : ContDiffOn ℝ 1 (Curvilinear.contravariantBasis Φ a) U :=
  hU.contDiffOn_iff.mpr fun y hy ↦
    contDiffAt_contravariantBasis (m := 1) (hΦ.contDiffAt (hU.mem_nhds hy)) (hJ y hy) a

private lemma contOn_volInv : ContinuousOn (fun y ↦ ((Curvilinear.volumeFactor Φ y)⁻¹ : ℝ)) U :=
  (cdOn_vol hU hΦ hJ).continuousOn.inv₀ fun y hy ↦ Curvilinear.volumeFactor_ne_zero
    ((hΦ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) (hJ y hy)

private lemma contOn_naiveVec (hbar : ℝ) (a : Fin D) {ψ : Euc D → ℂ} (hψ : ContDiffOn ℝ 1 ψ U) :
    ContinuousOn (naiveMomVecComp hbar Φ a ψ) U := (funext (naiveMomVecComp_def hbar Φ a ψ)) ▸
  (continuousOn_const (c := -Complex.I * (hbar : ℂ))).smul ((contOn_cd1 hU hψ a).smul
    (((toComplexVecCLM D).continuous.comp_continuousOn
      (cdOn_contra hU hΦ hJ a).continuousOn).congr fun _ _ ↦ (toComplexVecCLM_apply _).symm))

private lemma contOn_vecBreak (c : ℂ) (a : Fin D) {ψ : Euc D → ℂ} (hψ : ContinuousOn ψ U) :
    ContinuousOn (fun y ↦ (c * (((Curvilinear.volumeFactor Φ y)⁻¹ : ℝ) : ℂ) * ψ y) • toComplexVec
      (TauCeti.coordinateDeriv [a] (fun z ↦ Curvilinear.volumeFactor Φ z •
        Curvilinear.contravariantBasis Φ a z) y)) U :=
  ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    (contOn_volInv hU hΦ hJ))).mul hψ).smul (((toComplexVecCLM D).continuous.comp_continuousOn
      (contOn_cd1 hU ((cdOn_vol hU hΦ hJ).smul (cdOn_contra hU hΦ hJ a)) a)).congr fun _ _ ↦
        (toComplexVecCLM_apply _).symm)

private lemma contOn_scalBreak (c : ℂ) (a : Fin D) {ψ : Euc D → ℂ} (hψ : ContinuousOn ψ U) :
    ContinuousOn (fun y ↦ (c * (((Curvilinear.volumeFactor Φ y)⁻¹ * Curvilinear.partialDeriv a
      (Curvilinear.volumeFactor Φ) y : ℝ) : ℂ)) * ψ y) U := ((continuousOn_const (c := c)).mul
  (Complex.continuous_ofReal.comp_continuousOn ((contOn_volInv hU hΦ hJ).mul
    ((funext (Curvilinear.partialDeriv_def a _)) ▸ contOn_cd1 hU (cdOn_vol hU hΦ hJ) a)))).mul
    hψ |>.congr fun _ _ ↦ by simp only [Pi.mul_apply, Function.comp_apply]

private lemma intOn_vol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ψ : Euc D → ℂ} (hψs : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) {w : Euc D → ℂ}
    (hw : ContinuousOn w U) (hw0 : ∀ y ∈ U, ψ y = 0 → w y = 0) {F : Euc D → E}
    (hF : ContinuousOn F U) :
    IntegrableOn (fun y ↦ ((Curvilinear.volumeFactor Φ y : ℂ) * w y) • F y) U volume := by
  have h1 := (((Complex.continuous_ofReal.comp_continuousOn (cdOn_vol hU hΦ hJ).continuousOn).mul
    hw).smul hF |>.mono hψU).integrableOn_compact (μ := volume) hψs.isCompact
  have h2 : IntegrableOn (fun y ↦ ((Curvilinear.volumeFactor Φ y : ℂ) * w y) • F y)
      (U \ tsupport ψ) volume := integrableOn_zero.congr_fun (fun y hy ↦ by
    simp [hw0 y hy.1 (Function.notMem_support.mp fun hs ↦ hy.2 (subset_closure hs))])
    (hU.measurableSet.diff (isClosed_tsupport ψ).measurableSet)
  rw [show U = (U ∩ tsupport ψ) ∪ (U \ tsupport ψ) by ext y; simp]
  exact (h1.mono_set Set.inter_subset_right).union h2

private lemma intOn_volL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ψ : Euc D → ℂ} (hψ : ContinuousOn ψ U) (hψs : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    {F : Euc D → E} (hF : ContinuousOn F U) :
    IntegrableOn (fun y ↦ ((Curvilinear.volumeFactor Φ y : ℂ) * star (ψ y)) • F y) U volume :=
  intOn_vol hU hΦ hJ hψs hψU (Complex.continuous_conj.comp_continuousOn hψ)
    (by simp +contextual) hF

private lemma intOn_scalL {ψ : Euc D → ℂ} (hψ : ContinuousOn ψ U) (hψs : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) {f : Euc D → ℂ} (hf : ContinuousOn f U) :
    IntegrableOn (fun y ↦ (Curvilinear.volumeFactor Φ y : ℂ) * (star (ψ y) * f y)) U volume :=
  (intOn_volL hU hΦ hJ hψ hψs hψU hf).congr_fun (fun _ _ ↦ by simp [mul_assoc]) hU.measurableSet

private lemma intOn_vecR {χ : Euc D → ℂ} (hχ : ContinuousOn χ U) (hχs : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) {F : Euc D → EucC D} (hF : ContinuousOn F U) :
    IntegrableOn (fun y ↦ ((Curvilinear.volumeFactor Φ y : ℂ) * χ y) • conjVec (F y)) U volume :=
  intOn_vol hU hΦ hJ hχs hχU hχ (fun _ _ h0 ↦ h0)
    (((conjVecCLM D).continuous.comp_continuousOn hF).congr fun _ _ ↦ (conjVecCLM_apply _).symm)

private lemma intOn_scalR {χ : Euc D → ℂ} (hχ : ContinuousOn χ U) (hχs : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) {f : Euc D → ℂ} (hf : ContinuousOn f U) :
    IntegrableOn (fun y ↦ (Curvilinear.volumeFactor Φ y : ℂ) * (star (f y) * χ y)) U volume :=
  (intOn_vol hU hΦ hJ hχs hχU hχ (fun _ _ h0 ↦ h0)
    (Complex.continuous_conj.comp_continuousOn hf)).congr_fun
    (fun _ _ ↦ by simp only [Function.comp_apply, smul_eq_mul, Complex.star_def]; ring)
    hU.measurableSet

end DomainReg

private lemma int_sub_add_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Euc D)} {f1 f2 f3 : Euc D → E} (hf1 : IntegrableOn f1 U volume)
    (hf2 : IntegrableOn f2 U volume) (hf3 : IntegrableOn f3 U volume)
    (h : ∫ y in U, (f1 y - (f2 y + f3 y)) = 0) :
    (∫ y in U, f1 y) = (∫ y in U, f2 y) + (∫ y in U, f3 y) := by
  have hs := MeasureTheory.integral_sub hf1 (hf2.add hf3)
  have ha := MeasureTheory.integral_add hf2 hf3
  simp only [Pi.add_apply] at hs ha; rw [h, ha] at hs; exact eq_of_sub_eq_zero hs.symm

private lemma int_hermitian_half_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Euc D)} (hU : IsOpen U) {f1 f2 g1 g2 h : Euc D → E} (hf1 : IntegrableOn f1 U volume)
    (hf2 : IntegrableOn f2 U volume) (hg1 : IntegrableOn g1 U volume)
    (hg2 : IntegrableOn g2 U volume) (hh : IntegrableOn h U volume)
    (hibp : (∫ y in U, f1 y) = (∫ y in U, f2 y) + ∫ y in U, h y)
    (hadd : ∀ y ∈ U, h y + g1 y = g2 y) : (∫ y in U, f1 y + g1 y) = ∫ y in U, f2 y + g2 y := by
  rw [MeasureTheory.integral_add hf1 hg1, MeasureTheory.integral_add hf2 hg2, hibp, add_assoc]
  exact congrArg _ ((MeasureTheory.integral_add hh hg1).symm.trans
    (MeasureTheory.setIntegral_congr_fun hU.measurableSet hadd))

private lemma setInt_sum_vec {U : Set (Euc D)} {f : Fin D → Euc D → EucC D}
    (hf : ∀ i : Fin D, IntegrableOn (f i) U volume) :
    ∫ y in U, (∑ i : Fin D, f i y) = ∑ i : Fin D, ∫ y in U, f i y := by
  classical
  suffices h : ∀ t : Finset (Fin D), IntegrableOn (fun y ↦ ∑ i ∈ t, f i y) U volume ∧
      ∫ y in U, (∑ i ∈ t, f i y) = ∑ i ∈ t, ∫ y in U, f i y from (h Finset.univ).2
  intro t; induction t using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert i t hni ih => simp_rw [Finset.sum_insert hni]; exact ⟨(hf i).add ih.1,
      (MeasureTheory.integral_add (hf i) ih.1).trans (congrArg _ ih.2)⟩

private lemma ibp_vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Euc D)}
    (hU : IsOpen U) {ψ : Euc D → ℂ} (hψs : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    {F : Euc D → E} (hFcd : ContDiffOn ℝ 1 F U) (hF0 : ∀ y, ψ y = 0 → F y = 0) (a : Fin D) :
    ∫ q in U, TauCeti.coordinateDeriv [a] F q = 0 :=
  Curvilinear.setIntegral_coordinateDeriv_eq_zero hU hFcd
    (HasCompactSupport.of_support_subset_isCompact hψs.isCompact fun y hy ↦ by
      by_contra hn; exact hy (hF0 y (Function.notMem_support.mp fun hs ↦ hn (subset_closure hs))))
    (Set.Subset.trans (closure_mono fun y hy ↦ by
      by_contra hn; exact hy (hF0 y (Function.notMem_support.mp hn))) hψU) a

end Helpers

/-! ### Section 3.1: Frame expansion, integration by parts, and Hermiticity -/

section FrameAndHermiticity

variable {D : ℕ}

/-- Position vector expansion in the covariant basis. -/
theorem posVec_covariant_expansion
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΨ : DifferentiableAt ℝ Ψ (Φ q)) (hΦ : DifferentiableAt ℝ Φ q)
    (hΨΦ : ∀ᶠ y in nhds q, Ψ (Φ y) = y) :
    Φ q = ∑ a : Fin D, (∑ m : Fin D, Φ q m *
      Curvilinear.partialDeriv m (fun x ↦ Ψ x a) (Φ q)) • Curvilinear.covariantBasis Φ a q := by
  have hJ := Curvilinear.jacobianDet_ne_zero_of_local_inv hΨ hΦ hΨΦ
  conv_lhs => rw [Curvilinear.eq_sum_inner_contravariant_smul_covariant hΦ hJ (Φ q)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1; rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [RCLike.inner_apply, conj_trivial,
    Curvilinear.contravariantBasis_apply_eq_inv hΨ hΦ hΨΦ a m, mul_comm]

/-- Integration by parts for a naive curvilinear vector momentum component, exhibiting the
frame-divergence obstruction to Hermiticity. -/
theorem curvilinearVecInnerLeft_naiveMomVecComp (hbar : ℝ)
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {U : Set (EuclideanSpace ℝ (Fin D))}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U) (hJ : ∀ y ∈ U, Curvilinear.jacobianDet Φ y ≠ 0)
    (a : Fin D) {ψ χ : EuclideanSpace ℝ (Fin D) → ℂ} (hψ : ContDiffOn ℝ 1 ψ U)
    (hψ_supp : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (hχ : ContDiffOn ℝ 1 χ U)
    (hχ_supp : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    curvilinearVecInnerLeft Φ U ψ (naiveMomVecComp hbar Φ a χ) =
      curvilinearVecInnerRight Φ U (naiveMomVecComp hbar Φ a ψ) χ +
        curvilinearVecInnerRight Φ U (fun y ↦ ((-Complex.I * (hbar : ℂ) *
          (((Curvilinear.volumeFactor Φ y)⁻¹ : ℝ) : ℂ)) * ψ y) • toComplexVec
            (TauCeti.coordinateDeriv [a] (fun z ↦ Curvilinear.volumeFactor Φ z •
              Curvilinear.contravariantBasis Φ a z) y)) χ := by
  let F : Euc D → EucC D := fun y ↦ ((Curvilinear.volumeFactor Φ y : ℂ) * (star (ψ y) * χ y)) •
    toComplexVec (Curvilinear.contravariantBasis Φ a y)
  have hIBP : ∫ q in U, TauCeti.coordinateDeriv [a] F q = 0 := ibp_vanish hU hψ_supp hψU
    (((Complex.ofRealCLM.contDiff.comp_contDiffOn (cdOn_vol hU hΦ hJ)).mul
      ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hψ).mul hχ)).smul
      (((toComplexVecCLM D).contDiff.comp_contDiffOn (cdOn_contra hU hΦ hJ a)).congr
        fun _ _ ↦ (toComplexVecCLM_apply _).symm)) (fun y h0 ↦ by simp [h0]) a
  rw [curvilinearVecInnerLeft_def, curvilinearVecInnerRight_def, curvilinearVecInnerRight_def]
  refine int_sub_add_zero
    (intOn_volL hU hΦ hJ hψ.continuousOn hψ_supp hψU (contOn_naiveVec hU hΦ hJ hbar a hχ))
    (intOn_vecR hU hΦ hJ hχ.continuousOn hχ_supp hχU (contOn_naiveVec hU hΦ hJ hbar a hψ))
    (intOn_vecR hU hΦ hJ hχ.continuousOn hχ_supp hχU
      (contOn_vecBreak hU hΦ hJ (-Complex.I * (hbar : ℂ)) a hψ.continuousOn)) ?_
  rw [← show ∫ y in U, (-Complex.I * (hbar : ℂ)) • TauCeti.coordinateDeriv [a] F y = 0 from by
    rw [integral_smul, hIBP, smul_zero]]
  refine setIntegral_congr_fun hU.measurableSet fun y hy ↦ Eq.symm ?_
  have hΦy := hΦ.contDiffAt (hU.mem_nhds hy)
  have hVu := ((contDiffAt_volumeFactor (m := 1) hΦy (hJ y hy)).differentiableAt
    (by norm_num)).fun_smul (Curvilinear.differentiableAt_contravariantBasis hΦy (hJ y hy) a)
  have hψd := (hψ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hχd := (hχ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hψsd : DifferentiableAt ℝ (fun z ↦ star (ψ z)) y :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp y hψd
  rw [show F = fun z ↦ (star (ψ z) * χ z) • toComplexVec (Curvilinear.volumeFactor Φ z •
      Curvilinear.contravariantBasis Φ a z) from funext fun z ↦ by
      simp only [F, toComplexVec_smul, smul_smul]; ring_nf,
    coordinateDeriv_smul_complex (hψsd.fun_mul hχd) (differentiableAt_toComplexVec hVu) a,
    coordinateDeriv_mul_complex hψsd hχd a, coordinateDeriv_toComplexVec hVu a,
    coordinateDeriv_star hψd a]
  ext m; simp [naiveMomVecComp_apply, conjVec_apply, toComplexVec_apply]
  field_simp [Complex.ofReal_ne_zero.mpr
    (Curvilinear.volumeFactor_ne_zero (hΦy.differentiableAt (by norm_num)) (hJ y hy))]; ring

/-- Diagonal specialization (`χ = ψ`) of `curvilinearVecInnerLeft_naiveMomVecComp`. -/
theorem curvilinearVecInnerLeft_naiveMomVecComp_diag (hbar : ℝ)
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {U : Set (EuclideanSpace ℝ (Fin D))}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U) (hJ : ∀ y ∈ U, Curvilinear.jacobianDet Φ y ≠ 0)
    (a : Fin D) {ψ : EuclideanSpace ℝ (Fin D) → ℂ} (hψ : ContDiffOn ℝ 1 ψ U)
    (hψ_supp : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    curvilinearVecInnerLeft Φ U ψ (naiveMomVecComp hbar Φ a ψ) =
      curvilinearVecInnerRight Φ U (naiveMomVecComp hbar Φ a ψ) ψ +
        curvilinearVecInnerRight Φ U (fun y ↦ ((-Complex.I * (hbar : ℂ) *
          (((Curvilinear.volumeFactor Φ y)⁻¹ : ℝ) : ℂ)) * ψ y) • toComplexVec
            (TauCeti.coordinateDeriv [a] (fun z ↦ Curvilinear.volumeFactor Φ z •
              Curvilinear.contravariantBasis Φ a z) y)) ψ :=
  curvilinearVecInnerLeft_naiveMomVecComp hbar hU hΦ hJ a hψ hψ_supp hψU hψ hψ_supp hψU

/-- Scalar integration by parts for `naiveScalarMom` under the volume measure `√g`. -/
theorem curvilinearInner_naiveScalarMom_ibp (hbar : ℝ)
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {U : Set (EuclideanSpace ℝ (Fin D))}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U) (hJ : ∀ y ∈ U, Curvilinear.jacobianDet Φ y ≠ 0)
    (a : Fin D) {ψ χ : EuclideanSpace ℝ (Fin D) → ℂ} (hψ : ContDiffOn ℝ 1 ψ U)
    (hψ_supp : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (hχ : ContDiffOn ℝ 1 χ U)
    (hχ_supp : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    curvilinearInner Φ U ψ (naiveScalarMom hbar a χ) =
      curvilinearInner Φ U (naiveScalarMom hbar a ψ) χ +
        curvilinearInner Φ U (fun y ↦ (-Complex.I * (hbar : ℂ) *
          (((Curvilinear.volumeFactor Φ y)⁻¹ *
            Curvilinear.partialDeriv a (Curvilinear.volumeFactor Φ) y : ℝ) : ℂ)) * ψ y) χ := by
  let F : Euc D → ℂ := fun y ↦ (Curvilinear.volumeFactor Φ y : ℂ) * (star (ψ y) * χ y)
  have hIBP : ∫ q in U, TauCeti.coordinateDeriv [a] F q = 0 := ibp_vanish hU hψ_supp hψU
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (cdOn_vol hU hΦ hJ)).mul
      ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hψ).mul hχ))
    (fun y h0 ↦ by simp [h0]) a
  simp only [curvilinearInner_def]
  refine int_sub_add_zero
    (intOn_scalL hU hΦ hJ hψ.continuousOn hψ_supp hψU (contOn_naiveScalar hbar hU a hχ))
    (intOn_scalR hU hΦ hJ hχ.continuousOn hχ_supp hχU (contOn_naiveScalar hbar hU a hψ))
    (intOn_scalR hU hΦ hJ hχ.continuousOn hχ_supp hχU
      (contOn_scalBreak hU hΦ hJ (-Complex.I * (hbar : ℂ)) a hψ.continuousOn)) ?_
  rw [← show ∫ y in U, (-Complex.I * (hbar : ℂ)) * TauCeti.coordinateDeriv [a] F y = 0 from by
    simpa only [smul_eq_mul] using (integral_smul (-Complex.I * (hbar : ℂ))
      (fun y ↦ TauCeti.coordinateDeriv [a] F y)).trans (by rw [hIBP, smul_zero])]
  refine setIntegral_congr_fun hU.measurableSet fun y hy ↦ Eq.symm ?_
  have hΦy := hΦ.contDiffAt (hU.mem_nhds hy)
  have hV := (contDiffAt_volumeFactor (m := 1) hΦy (hJ y hy)).differentiableAt (by norm_num)
  have hψd := (hψ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hχd := (hχ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hψsd : DifferentiableAt ℝ (fun z ↦ star (ψ z)) y :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp y hψd
  change (-Complex.I * (hbar : ℂ)) * TauCeti.coordinateDeriv [a]
    (fun z ↦ (Curvilinear.volumeFactor Φ z : ℂ) * (star (ψ z) * χ z)) y = _
  rw [coordinateDeriv_ofReal_mul hV (hψsd.fun_mul hχd) a, coordinateDeriv_mul_complex hψsd hχd a,
    coordinateDeriv_star hψd a]; simp [naiveScalarMom_def]
  field_simp [Complex.ofReal_ne_zero.mpr
    (Curvilinear.volumeFactor_ne_zero (hΦy.differentiableAt (by norm_num)) (hJ y hy))]; ring

/-- Divergence-free frame identity expanded in terms of Christoffel symbols of the second kind.
-/
theorem div_volumeFactor_contravariantBasis_christoffel
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) :
    ((Curvilinear.volumeFactor Φ q)⁻¹ • ∑ i : Fin D, TauCeti.coordinateDeriv [i]
        (fun y ↦ Curvilinear.volumeFactor Φ y • Curvilinear.contravariantBasis Φ i y) q =
      ∑ i : Fin D, (∑ j : Fin D, Curvilinear.christoffelSecond Φ j i j q) •
          Curvilinear.contravariantBasis Φ i q -
        ∑ i : Fin D, ∑ j : Fin D, Curvilinear.christoffelSecond Φ i i j q •
          Curvilinear.contravariantBasis Φ j q) ∧
    (∑ i : Fin D, (∑ j : Fin D, Curvilinear.christoffelSecond Φ j i j q) •
        Curvilinear.contravariantBasis Φ i q -
      ∑ i : Fin D, ∑ j : Fin D, Curvilinear.christoffelSecond Φ i i j q •
        Curvilinear.contravariantBasis Φ j q = 0) := by
  suffices h1 : (Curvilinear.volumeFactor Φ q)⁻¹ • ∑ i : Fin D, TauCeti.coordinateDeriv [i]
        (fun y ↦ Curvilinear.volumeFactor Φ y • Curvilinear.contravariantBasis Φ i y) q =
      ∑ i : Fin D, (∑ j : Fin D, Curvilinear.christoffelSecond Φ j i j q) •
          Curvilinear.contravariantBasis Φ i q -
        ∑ i : Fin D, ∑ j : Fin D, Curvilinear.christoffelSecond Φ i i j q •
          Curvilinear.contravariantBasis Φ j q from
    ⟨h1, by rw [← h1,
      Curvilinear.sum_partialDeriv_volumeFactor_smul_contravariantBasis_eq_zero hΦ hJ, smul_zero]⟩
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_vol_smul_contra hΦ hJ i i, smul_add, smul_smul, smul_smul,
    Curvilinear.voss_weyl_identity hΦ hJ i, inv_mul_cancel₀
      (Curvilinear.volumeFactor_ne_zero (hΦ.differentiableAt (by norm_num)) hJ),
    one_smul, Curvilinear.partialDeriv_contravariantBasis hΦ hJ i i, ← sub_eq_add_neg]

/-- Integration by parts for the full momentum operator `momVec`, isolating the summed
frame-divergence term. -/
theorem curvilinearVecInnerLeft_momVec_ibp (hbar : ℝ)
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {U : Set (EuclideanSpace ℝ (Fin D))}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U) (hJ : ∀ y ∈ U, Curvilinear.jacobianDet Φ y ≠ 0)
    {ψ χ : EuclideanSpace ℝ (Fin D) → ℂ} (hψ : ContDiffOn ℝ 1 ψ U)
    (hψ_supp : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (hχ : ContDiffOn ℝ 1 χ U)
    (hχ_supp : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    curvilinearVecInnerLeft Φ U ψ (momVec hbar Φ χ) =
      curvilinearVecInnerRight Φ U (momVec hbar Φ ψ) χ +
        curvilinearVecInnerRight Φ U (fun y ↦ ((-Complex.I * (hbar : ℂ) *
          (((Curvilinear.volumeFactor Φ y)⁻¹ : ℝ) : ℂ)) * ψ y) • toComplexVec
            (∑ i : Fin D, TauCeti.coordinateDeriv [i] (fun z ↦ Curvilinear.volumeFactor Φ z •
              Curvilinear.contravariantBasis Φ i z) y)) χ := by
  simp only [curvilinearVecInnerLeft_def, curvilinearVecInnerRight_def, momVec_def,
    toComplexVec_sum, conjVec_sum, Finset.smul_sum]
  rw [setInt_sum_vec fun a ↦ intOn_volL hU hΦ hJ hψ.continuousOn hψ_supp hψU
      (contOn_naiveVec hU hΦ hJ hbar a hχ),
    setInt_sum_vec fun a ↦ intOn_vecR hU hΦ hJ hχ.continuousOn hχ_supp hχU
      (contOn_naiveVec hU hΦ hJ hbar a hψ),
    setInt_sum_vec fun a ↦ intOn_vecR hU hΦ hJ hχ.continuousOn hχ_supp hχU
      (contOn_vecBreak hU hΦ hJ (-Complex.I * (hbar : ℂ)) a hψ.continuousOn),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simpa only [curvilinearVecInnerLeft_def, curvilinearVecInnerRight_def] using
      curvilinearVecInnerLeft_naiveMomVecComp hbar hU hΦ hJ a hψ hψ_supp hψU hχ hχ_supp hχU

/-- Hermiticity of the full curvilinear momentum operator `momVec` on compactly supported
`C¹` functions. -/
theorem momVec_hermitian (hbar : ℝ)
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {U : Set (EuclideanSpace ℝ (Fin D))}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U) (hJ : ∀ y ∈ U, Curvilinear.jacobianDet Φ y ≠ 0)
    {ψ χ : EuclideanSpace ℝ (Fin D) → ℂ} (hψ : ContDiffOn ℝ 1 ψ U)
    (hψ_supp : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (hχ : ContDiffOn ℝ 1 χ U)
    (hχ_supp : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    curvilinearVecInnerLeft Φ U ψ (momVec hbar Φ χ) =
      curvilinearVecInnerRight Φ U (momVec hbar Φ ψ) χ := by
  rw [curvilinearVecInnerLeft_momVec_ibp hbar hU hΦ hJ hψ hψ_supp hψU hχ hχ_supp hχU,
    show curvilinearVecInnerRight Φ U (fun y ↦ ((-Complex.I * (hbar : ℂ) *
        (((Curvilinear.volumeFactor Φ y)⁻¹ : ℝ) : ℂ)) * ψ y) • toComplexVec (∑ i : Fin D,
          TauCeti.coordinateDeriv [i] (fun z ↦ Curvilinear.volumeFactor Φ z •
            Curvilinear.contravariantBasis Φ i z) y)) χ = 0 from by
      rw [curvilinearVecInnerRight_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [Curvilinear.sum_partialDeriv_volumeFactor_smul_contravariantBasis_eq_zero
        (hΦ.contDiffAt (hU.mem_nhds hy)) (hJ y hy), toComplexVec_zero, smul_zero, conjVec_zero,
        smul_zero], add_zero]

/-- The Hermitian vector momentum components sum pointwise to the full momentum operator. -/
theorem sum_hermitianMomVecComp_eq_momVec (hbar : ℝ)
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    {q : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ 2 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) :
    ∑ a : Fin D, hermitianMomVecComp hbar Φ a ψ q = momVec hbar Φ ψ q := by
  simp only [hermitianMomVecComp_def, momVec_def, naiveMomVecComp_def, smul_add,
    Finset.sum_add_distrib, ← Finset.smul_sum, ← toComplexVec_sum]
  rw [Curvilinear.sum_partialDeriv_volumeFactor_smul_contravariantBasis_eq_zero hΦ hJ,
    toComplexVec_zero, smul_zero, smul_zero, smul_zero, add_zero]

/-- Hermiticity of each Hermitian vector momentum component `hermitianMomVecComp` on compactly
supported `C¹` functions. -/
theorem hermitianMomVecComp_hermitian (hbar : ℝ)
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {U : Set (EuclideanSpace ℝ (Fin D))}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U) (hJ : ∀ y ∈ U, Curvilinear.jacobianDet Φ y ≠ 0)
    (a : Fin D) {ψ χ : EuclideanSpace ℝ (Fin D) → ℂ} (hψ : ContDiffOn ℝ 1 ψ U)
    (hψ_supp : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (hχ : ContDiffOn ℝ 1 χ U)
    (hχ_supp : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    curvilinearVecInnerLeft Φ U ψ (hermitianMomVecComp hbar Φ a χ) =
      curvilinearVecInnerRight Φ U (hermitianMomVecComp hbar Φ a ψ) χ := by
  let B : (Euc D → ℂ) → Euc D → EucC D := fun f y ↦ (((-Complex.I * (hbar : ℂ) * 2⁻¹) *
    (((Curvilinear.volumeFactor Φ y)⁻¹ : ℝ) : ℂ)) * f y) • toComplexVec
      (TauCeti.coordinateDeriv [a] (fun z ↦ Curvilinear.volumeFactor Φ z •
        Curvilinear.contravariantBasis Φ a z) y)
  have hdec : ∀ f y, hermitianMomVecComp hbar Φ a f y = naiveMomVecComp hbar Φ a f y + B f y :=
    fun f y ↦ by ext m; simp [hermitianMomVecComp_apply, naiveMomVecComp_apply, B]; ring
  have hIBP := curvilinearVecInnerLeft_naiveMomVecComp hbar hU hΦ hJ a hψ hψ_supp hψU hχ hχ_supp
    hχU
  simp only [curvilinearVecInnerLeft_def, curvilinearVecInnerRight_def, hdec, conjVec_add,
    smul_add] at hIBP ⊢
  refine int_hermitian_half_shift hU
    (intOn_volL hU hΦ hJ hψ.continuousOn hψ_supp hψU (contOn_naiveVec hU hΦ hJ hbar a hχ))
    (intOn_vecR hU hΦ hJ hχ.continuousOn hχ_supp hχU (contOn_naiveVec hU hΦ hJ hbar a hψ))
    (intOn_volL hU hΦ hJ hψ.continuousOn hψ_supp hψU
      (contOn_vecBreak hU hΦ hJ (-Complex.I * (hbar : ℂ) * 2⁻¹) a hχ.continuousOn))
    (intOn_vecR hU hΦ hJ hχ.continuousOn hχ_supp hχU
      (contOn_vecBreak hU hΦ hJ (-Complex.I * (hbar : ℂ) * 2⁻¹) a hψ.continuousOn))
    (intOn_vecR hU hΦ hJ hχ.continuousOn hχ_supp hχU
      (contOn_vecBreak hU hΦ hJ (-Complex.I * (hbar : ℂ)) a hψ.continuousOn)) hIBP fun y _ ↦ ?_
  ext m; simp [B, conjVec_apply, toComplexVec_apply]; ring

end FrameAndHermiticity

/-! ### Section 3.2: Laplace–Beltrami operator and Heisenberg equation of motion -/

section HeisenbergEquation

variable {D : ℕ}

/-- Expanded second-order coordinate form of the Laplace–Beltrami operator. -/
theorem laplaceBeltramiCoord_eq_expanded
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) (hΦ : ContDiffAt ℝ 3 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (hψ : ContDiffAt ℝ 2 ψ q) :
    laplaceBeltramiCoord Φ ψ q =
      ∑ i : Fin D, ∑ j : Fin D, (((Curvilinear.volumeFactor Φ q)⁻¹ * Curvilinear.partialDeriv i
        (fun y ↦ Curvilinear.volumeFactor Φ y * Curvilinear.invMetricMatrix Φ y i j) q : ℝ) :
        ℂ) * TauCeti.coordinateDeriv [j] ψ q +
      ∑ i : Fin D, ∑ j : Fin D, (Curvilinear.invMetricMatrix Φ q i j : ℂ) *
        TauCeti.coordinateDeriv [i] (TauCeti.coordinateDeriv [j] ψ) q := by
  have hΦ2 : ContDiffAt ℝ 2 Φ q := hΦ.of_le (by norm_num)
  have hV := (contDiffAt_volumeFactor (m := 1) hΦ2 hJ).differentiableAt (by norm_num)
  have hg := fun i j ↦
    (contDiffAt_invMetricMatrix_entry (m := 1) hΦ2 hJ i j).differentiableAt (by norm_num)
  have hfd : ∀ i j : Fin D, DifferentiableAt ℝ (fun y ↦ ((Curvilinear.volumeFactor Φ y *
      Curvilinear.invMetricMatrix Φ y i j : ℝ) : ℂ) * TauCeti.coordinateDeriv [j] ψ y) q :=
    fun i j ↦ (Complex.ofRealCLM.differentiableAt.comp q (hV.fun_mul (hg i j))).fun_mul
      (differentiableAt_coordinateDeriv hψ j)
  have hterm : ∀ i : Fin D, TauCeti.coordinateDeriv [i] (fun y ↦
      (Curvilinear.volumeFactor Φ y : ℂ) * ∑ j : Fin D,
        (Curvilinear.invMetricMatrix Φ y i j : ℂ) * TauCeti.coordinateDeriv [j] ψ y) q =
      ∑ j : Fin D, ((Curvilinear.partialDeriv i (fun y ↦ Curvilinear.volumeFactor Φ y *
        Curvilinear.invMetricMatrix Φ y i j) q : ℂ) * TauCeti.coordinateDeriv [j] ψ q +
        ((Curvilinear.volumeFactor Φ q * Curvilinear.invMetricMatrix Φ q i j : ℝ) : ℂ) *
          TauCeti.coordinateDeriv [i] (TauCeti.coordinateDeriv [j] ψ) q) := fun i ↦ by
    rw [show (fun y ↦ (Curvilinear.volumeFactor Φ y : ℂ) * ∑ j : Fin D,
          (Curvilinear.invMetricMatrix Φ y i j : ℂ) * TauCeti.coordinateDeriv [j] ψ y) =
        fun y ↦ ∑ j : Fin D, ((Curvilinear.volumeFactor Φ y *
          Curvilinear.invMetricMatrix Φ y i j : ℝ) : ℂ) * TauCeti.coordinateDeriv [j] ψ y from
      funext fun y ↦ by simp_rw [Finset.mul_sum, Complex.ofReal_mul, mul_assoc],
      coordinateDeriv_finset_sum Finset.univ _ (fun j _ ↦ hfd i j) i]
    exact Finset.sum_congr rfl fun j _ ↦ coordinateDeriv_ofReal_mul (hV.fun_mul (hg i j))
      (differentiableAt_coordinateDeriv hψ j) i
  rw [laplaceBeltramiCoord_def]; simp_rw [hterm, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  · rw [Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]
  · rw [Complex.ofReal_mul]; field_simp [Complex.ofReal_ne_zero.mpr
      (Curvilinear.volumeFactor_ne_zero (hΦ2.differentiableAt (by norm_num)) hJ)]

private noncomputable abbrev lbDrift (Φ : Euc D → Euc D) (f : Euc D → ℂ) (y : Euc D) : ℂ :=
  ∑ i : Fin D, ∑ j : Fin D, (((Curvilinear.volumeFactor Φ y)⁻¹ * Curvilinear.partialDeriv i
    (fun z ↦ Curvilinear.volumeFactor Φ z * Curvilinear.invMetricMatrix Φ z i j) y : ℝ) : ℂ) *
    TauCeti.coordinateDeriv [j] f y

private noncomputable abbrev lbHess (Φ : Euc D → Euc D) (f : Euc D → ℂ) (y : Euc D) : ℂ :=
  ∑ i : Fin D, ∑ j : Fin D, (Curvilinear.invMetricMatrix Φ y i j : ℂ) *
    TauCeti.coordinateDeriv [i] (TauCeti.coordinateDeriv [j] f) y

private lemma heisenberg_div_term {Φ : Euc D → Euc D} {q : Euc D} (hΦ2 : ContDiffAt ℝ 2 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (m : Fin D) :
    ∑ i : Fin D, ∑ j : Fin D, (((Curvilinear.volumeFactor Φ q)⁻¹ * Curvilinear.partialDeriv i
        (fun z ↦ Curvilinear.volumeFactor Φ z * Curvilinear.invMetricMatrix Φ z i j) q : ℝ) : ℂ) *
        (Curvilinear.covariantBasis Φ j q m : ℂ) +
      ∑ i : Fin D, ∑ j : Fin D, (Curvilinear.invMetricMatrix Φ q i j : ℂ) *
        (Curvilinear.partialDeriv i (fun y ↦ Curvilinear.covariantBasis Φ j y m) q : ℂ) =
      ((Curvilinear.volumeFactor Φ q)⁻¹ : ℂ) * ∑ i : Fin D, (TauCeti.coordinateDeriv [i]
        (fun y ↦ Curvilinear.volumeFactor Φ y • Curvilinear.contravariantBasis Φ i y) q m : ℂ) := by
  have hV := (contDiffAt_volumeFactor (m := 1) hΦ2 hJ).differentiableAt (by norm_num)
  have hg := fun i j ↦
    (contDiffAt_invMetricMatrix_entry (m := 1) hΦ2 hJ i j).differentiableAt (by norm_num)
  have hu : ∀ j, DifferentiableAt ℝ (fun y ↦ Curvilinear.covariantBasis Φ j y m) q := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp q
      (Curvilinear.differentiableAt_covariantBasis hΦ2 j)
  suffices hVr : ∑ i : Fin D, ∑ j : Fin D, ((Curvilinear.volumeFactor Φ q)⁻¹ *
        Curvilinear.partialDeriv i (fun z ↦ Curvilinear.volumeFactor Φ z *
          Curvilinear.invMetricMatrix Φ z i j) q) * Curvilinear.covariantBasis Φ j q m +
      ∑ i : Fin D, ∑ j : Fin D, Curvilinear.invMetricMatrix Φ q i j *
        Curvilinear.partialDeriv i (fun y ↦ Curvilinear.covariantBasis Φ j y m) q =
      (Curvilinear.volumeFactor Φ q)⁻¹ * ∑ i : Fin D, TauCeti.coordinateDeriv [i] (fun y ↦
        Curvilinear.volumeFactor Φ y • Curvilinear.contravariantBasis Φ i y) q m by
    simpa only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv]
      using congrArg Complex.ofReal hVr
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordDeriv_apply_eq_partialDeriv (hV.fun_smul
    (Curvilinear.differentiableAt_contravariantBasis hΦ2 hJ i)) i m, show (fun y ↦
      (Curvilinear.volumeFactor Φ y • Curvilinear.contravariantBasis Φ i y) m) = fun y ↦ ∑ j,
      (Curvilinear.volumeFactor Φ y * Curvilinear.invMetricMatrix Φ y i j) *
        Curvilinear.covariantBasis Φ j y m from funext fun y ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, contra_apply_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    Curvilinear.partialDeriv_finset_sum Finset.univ (fun j _ ↦
      (hV.fun_mul (hg i j)).fun_mul (hu j)) i, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Curvilinear.partialDeriv_mul (hV.fun_mul (hg i j)) (hu j) i]
  field_simp [Curvilinear.volumeFactor_ne_zero (hΦ2.differentiableAt (by norm_num)) hJ]

private lemma heisenberg_comm_expanded {Φ : Euc D → Euc D} {ψ : Euc D → ℂ} {q : Euc D}
    (hbar : ℝ) (hΦ : ContDiffAt ℝ 3 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0)
    (hψ : ContDiffAt ℝ 2 ψ q) :
    ((Complex.I * (hbar : ℂ)) / 2) •
        (vecScalarComm (posVecMul Φ) (lbDrift Φ) ψ q +
          vecScalarComm (posVecMul Φ) (lbHess Φ) ψ q) =
      (-Complex.I * (hbar : ℂ)) • (∑ i : Fin D, TauCeti.coordinateDeriv [i] ψ q •
            toComplexVec (Curvilinear.contravariantBasis Φ i q) +
          (((2 * Curvilinear.volumeFactor Φ q)⁻¹ : ℝ) : ℂ) • (ψ q • ∑ i : Fin D, toComplexVec
            (TauCeti.coordinateDeriv [i] (fun y ↦ Curvilinear.volumeFactor Φ y •
              Curvilinear.contravariantBasis Φ i y) q))) := by
  have hΦ2 : ContDiffAt ℝ 2 Φ q := hΦ.of_le (by norm_num)
  have hΦd := hΦ2.differentiableAt (by norm_num)
  have hΦev := (hΦ2.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hψev := (hψ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  ext m
  have hΦm : ∀ y, DifferentiableAt ℝ Φ y → DifferentiableAt ℝ (fun z ↦ Φ z m) y :=
    fun y hy ↦ (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp y hy
  have hΦmev : ∀ᶠ y in nhds q, DifferentiableAt ℝ (fun z ↦ (Φ z m : ℂ)) y :=
    hΦev.mono fun y hy ↦ Complex.ofRealCLM.differentiableAt.comp y (hΦm y hy)
  have hd1 : ∀ j : Fin D, ∀ᶠ y in nhds q, TauCeti.coordinateDeriv [j]
      (fun z ↦ ψ z * (Φ z m : ℂ)) y = TauCeti.coordinateDeriv [j] ψ y * (Φ y m : ℂ) +
        ψ y * (Curvilinear.covariantBasis Φ j y m : ℂ) := fun j ↦ by
    filter_upwards [hψev, hΦev, hΦmev] with y hyψ hyΦ hyΦm
    rw [coordinateDeriv_mul_complex hyψ hyΦm j, coordinateDeriv_ofReal (hΦm y hyΦ) j,
      Curvilinear.covariantBasis_apply hyΦ j m, Curvilinear.jacobianMatrix_apply]
  have hd2 : ∀ i j : Fin D, TauCeti.coordinateDeriv [i] (TauCeti.coordinateDeriv [j]
        (fun z ↦ ψ z * (Φ z m : ℂ))) q =
      TauCeti.coordinateDeriv [i] (TauCeti.coordinateDeriv [j] ψ) q * (Φ q m : ℂ) +
        TauCeti.coordinateDeriv [j] ψ q * (Curvilinear.covariantBasis Φ i q m : ℂ) +
        TauCeti.coordinateDeriv [i] ψ q * (Curvilinear.covariantBasis Φ j q m : ℂ) +
        ψ q * (Curvilinear.partialDeriv i (fun y ↦ Curvilinear.covariantBasis Φ j y m) q : ℂ) :=
    fun i j ↦ by
      have hu : DifferentiableAt ℝ (fun y ↦ Curvilinear.covariantBasis Φ j y m) q :=
        (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp q
          (Curvilinear.differentiableAt_covariantBasis hΦ2 j)
      have huc : DifferentiableAt ℝ (fun y ↦ (Curvilinear.covariantBasis Φ j y m : ℂ)) q :=
        Complex.ofRealCLM.differentiableAt.comp q hu
      have hdj := differentiableAt_coordinateDeriv hψ j
      rw [coordinateDeriv_congr_eventuallyEq (hd1 j) i,
        coordinateDeriv_add (hdj.fun_mul hΦmev.self_of_nhds) (hψev.self_of_nhds.fun_mul huc) i,
        coordinateDeriv_mul_complex hdj hΦmev.self_of_nhds i,
        coordinateDeriv_mul_complex hψev.self_of_nhds huc i, coordinateDeriv_ofReal (hΦm q hΦd) i,
        Curvilinear.covariantBasis_apply hΦd i m, Curvilinear.jacobianMatrix_apply,
        coordinateDeriv_ofReal hu i]; ring
  have hsym : ∀ f : Fin D → ℂ, ∑ i, ∑ j, (Curvilinear.invMetricMatrix Φ q i j : ℂ) *
      (f i * (Curvilinear.covariantBasis Φ j q m : ℂ)) =
      ∑ i, f i * (Curvilinear.contravariantBasis Φ i q m : ℂ) := fun f ↦ Finset.sum_congr rfl
    fun i _ ↦ by rw [contra_apply_eq_sum, Complex.ofReal_sum, Finset.mul_sum]; exact
      Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_mul]; ring
  have hsym1 : ∑ i, ∑ j, (Curvilinear.invMetricMatrix Φ q i j : ℂ) *
      (TauCeti.coordinateDeriv [j] ψ q * (Curvilinear.covariantBasis Φ i q m : ℂ)) =
      ∑ i, TauCeti.coordinateDeriv [i] ψ q * (Curvilinear.contravariantBasis Φ i q m : ℂ) := by
    rw [Finset.sum_comm]; simp_rw [show ∀ i j, Curvilinear.invMetricMatrix Φ q j i =
      Curvilinear.invMetricMatrix Φ q i j from fun i j ↦
        congrFun (congrFun (Curvilinear.invMetricMatrix_isSymm Φ q).eq i) j]; exact hsym _
  have hL1 : vecScalarComm (posVecMul Φ) (lbDrift Φ) ψ q m = -ψ q * ∑ i : Fin D, ∑ j : Fin D,
      (((Curvilinear.volumeFactor Φ q)⁻¹ * Curvilinear.partialDeriv i (fun z ↦
        Curvilinear.volumeFactor Φ z * Curvilinear.invMetricMatrix Φ z i j) q : ℝ) : ℂ) *
        (Curvilinear.covariantBasis Φ j q m : ℂ) := by
    simp only [vecScalarComm_apply, posVecMul_apply, lbDrift, (hd1 _).self_of_nhds, Finset.sum_mul,
      mul_add, Finset.sum_add_distrib]
    simp_rw [mul_left_comm _ (ψ q), ← Finset.mul_sum, mul_assoc]; ring
  have hL2 : vecScalarComm (posVecMul Φ) (lbHess Φ) ψ q m = -2 * ∑ i : Fin D,
        TauCeti.coordinateDeriv [i] ψ q * (Curvilinear.contravariantBasis Φ i q m : ℂ) -
      ψ q * ∑ i : Fin D, ∑ j : Fin D, (Curvilinear.invMetricMatrix Φ q i j : ℂ) *
        (Curvilinear.partialDeriv i (fun y ↦ Curvilinear.covariantBasis Φ j y m) q : ℂ) := by
    simp only [vecScalarComm_apply, posVecMul_apply, lbHess, hd2, Finset.sum_mul, mul_add,
      Finset.sum_add_distrib]
    rw [hsym1, hsym (fun i ↦ TauCeti.coordinateDeriv [i] ψ q)]
    simp_rw [mul_left_comm _ (ψ q), ← Finset.mul_sum, mul_assoc]; ring
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, euclideanSpaceC_sum_apply,
    toComplexVec_apply]
  rw [hL1, hL2, show ∀ x y z : ℂ, (-ψ q * x + (-2 * y - ψ q * z)) = -2 * y - ψ q * (x + z) from
    fun _ _ _ ↦ by ring, heisenberg_div_term hΦ2 hJ m]; push_cast; ring

/-- Curvilinear Heisenberg equation of motion `(m / (i ħ)) [r, H] ψ = momVec hbar Φ ψ` with
intermediate drift-plus-Hessian commutator decomposition. -/
theorem heisenberg_eq_motion_general (hbar mass : ℝ) (V : EuclideanSpace ℝ (Fin D) → ℂ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (hm : mass ≠ 0)
    (hh : hbar ≠ 0) (hΦ : ContDiffAt ℝ 3 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0)
    (hψ : ContDiffAt ℝ 2 ψ q) :
    let L1 : (EuclideanSpace ℝ (Fin D) → ℂ) → EuclideanSpace ℝ (Fin D) → ℂ :=
      fun f y ↦ ∑ i : Fin D, ∑ j : Fin D, (((Curvilinear.volumeFactor Φ y)⁻¹ *
        Curvilinear.partialDeriv i (fun z ↦ Curvilinear.volumeFactor Φ z *
          Curvilinear.invMetricMatrix Φ z i j) y : ℝ) : ℂ) * TauCeti.coordinateDeriv [j] f y
    let L2 : (EuclideanSpace ℝ (Fin D) → ℂ) → EuclideanSpace ℝ (Fin D) → ℂ :=
      fun f y ↦ ∑ i : Fin D, ∑ j : Fin D, (Curvilinear.invMetricMatrix Φ y i j : ℂ) *
        TauCeti.coordinateDeriv [i] (TauCeti.coordinateDeriv [j] f) y
    (((mass : ℂ) / (Complex.I * (hbar : ℂ))) •
        vecScalarComm (posVecMul Φ) (hamiltonian hbar mass V Φ) ψ q =
      ((Complex.I * (hbar : ℂ)) / 2) •
        (vecScalarComm (posVecMul Φ) L1 ψ q + vecScalarComm (posVecMul Φ) L2 ψ q)) ∧
    (((Complex.I * (hbar : ℂ)) / 2) •
        (vecScalarComm (posVecMul Φ) L1 ψ q + vecScalarComm (posVecMul Φ) L2 ψ q) =
      (-Complex.I * (hbar : ℂ)) • (∑ i : Fin D, TauCeti.coordinateDeriv [i] ψ q •
          toComplexVec (Curvilinear.contravariantBasis Φ i q) +
        (((2 * Curvilinear.volumeFactor Φ q)⁻¹ : ℝ) : ℂ) • (ψ q • ∑ i : Fin D, toComplexVec
          (TauCeti.coordinateDeriv [i] (fun y ↦ Curvilinear.volumeFactor Φ y •
            Curvilinear.contravariantBasis Φ i y) q)))) ∧
    ((-Complex.I * (hbar : ℂ)) • (∑ i : Fin D, TauCeti.coordinateDeriv [i] ψ q •
          toComplexVec (Curvilinear.contravariantBasis Φ i q) +
        (((2 * Curvilinear.volumeFactor Φ q)⁻¹ : ℝ) : ℂ) • (ψ q • ∑ i : Fin D, toComplexVec
          (TauCeti.coordinateDeriv [i] (fun y ↦ Curvilinear.volumeFactor Φ y •
            Curvilinear.contravariantBasis Φ i y) q))) = momVec hbar Φ ψ q) := by
  intro L1 L2; have hΦ2 : ContDiffAt ℝ 2 Φ q := hΦ.of_le (by norm_num)
  refine ⟨?_, heisenberg_comm_expanded hbar hΦ hJ hψ, ?_⟩
  · ext m; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, vecScalarComm_apply,
      posVecMul_apply, hamiltonian_def, laplaceBeltramiCoord_eq_expanded Φ ψ q hΦ hJ hψ,
      laplaceBeltramiCoord_eq_expanded Φ (fun y ↦ ψ y * (Φ y m : ℂ)) q hΦ hJ (hψ.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp q
          ((EuclideanSpace.proj (𝕜 := ℝ) m).contDiff.contDiffAt.comp q hΦ2)))]
    have hc : ((mass : ℂ) / (Complex.I * (hbar : ℂ))) *
        ((-(hbar ^ 2) / (2 * mass) : ℝ) : ℂ) = (Complex.I * (hbar : ℂ)) / 2 := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hm, Complex.ofReal_ne_zero.mpr hh,
        Complex.I_ne_zero]; rw [Complex.I_sq]
    change _ = (Complex.I * (hbar : ℂ)) / 2 * ((L1 ψ q * (Φ q m : ℂ) -
      L1 (fun y ↦ ψ y * (Φ y m : ℂ)) q) + (L2 ψ q * (Φ q m : ℂ) -
        L2 (fun y ↦ ψ y * (Φ y m : ℂ)) q))
    rw [← hc]; ring
  · rw [← toComplexVec_sum,
      Curvilinear.sum_partialDeriv_volumeFactor_smul_contravariantBasis_eq_zero hΦ2 hJ,
      toComplexVec_zero, smul_zero, smul_zero, add_zero, Finset.smul_sum]
    simp only [momVec_def, naiveMomVecComp_def]

end HeisenbergEquation

/-! ### Section 3.3 and Appendix A.2: Christoffel expansions, symmetrization, and projections -/

section SymmetrizationAndProjections

variable {D : ℕ}

/-- Expanded action of `hermitianMomVecComp` displaying the `1 / 2` factor on `∂_b u^b`. -/
theorem hermitianMomVecComp_expanded_action (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (b : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D))
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) :
    hermitianMomVecComp hbar Φ b ψ q = (-Complex.I * (hbar : ℂ)) •
      (TauCeti.coordinateDeriv [b] ψ q • toComplexVec (Curvilinear.contravariantBasis Φ b q) +
        ((((2 * Curvilinear.volumeFactor Φ q)⁻¹ *
          Curvilinear.partialDeriv b (Curvilinear.volumeFactor Φ) q : ℝ) : ℂ) * ψ q) •
          toComplexVec (Curvilinear.contravariantBasis Φ b q) +
        ((2⁻¹ : ℂ) * ψ q) • toComplexVec (TauCeti.coordinateDeriv [b]
          (Curvilinear.contravariantBasis Φ b) q)) := by
  rw [hermitianMomVecComp_def, partialDeriv_vol_smul_contra hΦ hJ b b]; ext m
  simp [toComplexVec_apply]
  field_simp [Complex.ofReal_ne_zero.mpr
    (Curvilinear.volumeFactor_ne_zero (hΦ.differentiableAt (by norm_num)) hJ)]; ring

/-- Christoffel expansion of `hermitianMomVecComp`. -/
theorem hermitianMomVecComp_christoffel (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D))
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) :
    hermitianMomVecComp hbar Φ a ψ q = (-Complex.I * (hbar : ℂ)) •
      (TauCeti.coordinateDeriv [a] ψ q • toComplexVec (Curvilinear.contravariantBasis Φ a q) +
        (((2⁻¹ * ∑ k : Fin D, Curvilinear.christoffelSecond Φ k a k q : ℝ) : ℂ) * ψ q) •
          toComplexVec (Curvilinear.contravariantBasis Φ a q) - ((2⁻¹ : ℂ) * ψ q) •
          ∑ k : Fin D, (Curvilinear.christoffelSecond Φ a a k q : ℂ) •
            toComplexVec (Curvilinear.contravariantBasis Φ k q)) := by
  rw [hermitianMomVecComp_expanded_action hbar Φ a ψ q hΦ hJ,
    Curvilinear.partialDeriv_contravariantBasis hΦ hJ a a, toComplexVec_neg, toComplexVec_sum,
    show (2 * Curvilinear.volumeFactor Φ q)⁻¹ * Curvilinear.partialDeriv a
      (Curvilinear.volumeFactor Φ) q = 2⁻¹ * ∑ k : Fin D, Curvilinear.christoffelSecond Φ k a k q
      from by rw [← Curvilinear.voss_weyl_identity hΦ hJ a]; ring]
  ext m; simp [euclideanSpaceC_sum_apply, toComplexVec_apply]; ring

/-- Explicit `D = 3, a = 0` specialization of `hermitianMomVecComp_christoffel`. -/
theorem hermitianMomVecComp_christoffel_three_zero (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (q : EuclideanSpace ℝ (Fin 3)) (hΦ : ContDiffAt ℝ 2 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) :
    hermitianMomVecComp hbar Φ 0 ψ q = (-Complex.I * (hbar : ℂ)) •
      ((TauCeti.coordinateDeriv [0] ψ q + (((2⁻¹ * (Curvilinear.christoffelSecond Φ 1 0 1 q +
            Curvilinear.christoffelSecond Φ 2 0 2 q) : ℝ) : ℂ) * ψ q)) •
          toComplexVec (Curvilinear.contravariantBasis Φ 0 q) -
        (((2⁻¹ * Curvilinear.christoffelSecond Φ 0 0 1 q : ℝ) : ℂ) * ψ q) •
          toComplexVec (Curvilinear.contravariantBasis Φ 1 q) -
        (((2⁻¹ * Curvilinear.christoffelSecond Φ 0 0 2 q : ℝ) : ℂ) * ψ q) •
          toComplexVec (Curvilinear.contravariantBasis Φ 2 q)) := by
  rw [hermitianMomVecComp_christoffel hbar Φ 0 ψ q hΦ hJ]; congr 1; ext m
  simp [Fin.sum_univ_three, toComplexVec_apply]; ring

/-- Symmetrized operator representation of `hermitianMomVecComp` in terms of `canonMom` and
the contravariant basis vector `u^a`. -/
theorem hermitianMomVecComp_eq_symVecScalarOp (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (hΦ : ContDiffAt ℝ 2 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (hψ : DifferentiableAt ℝ ψ q) :
    hermitianMomVecComp hbar Φ a ψ q = symVecScalarOp
      (fun y ↦ toComplexVec (Curvilinear.contravariantBasis Φ a y)) (canonMom hbar Φ a) ψ q := by
  have hu : ∀ m, DifferentiableAt ℝ (fun y ↦ Curvilinear.contravariantBasis Φ a y m) q := fun m ↦
    (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp q
      (Curvilinear.differentiableAt_contravariantBasis hΦ hJ a)
  ext m; have huc : DifferentiableAt ℝ (fun y ↦ (Curvilinear.contravariantBasis Φ a y m : ℂ)) q :=
    Complex.ofRealCLM.differentiableAt.comp q (hu m)
  simp only [hermitianMomVecComp_apply, symVecScalarOp_apply, toComplexVec_apply, canonMom_def,
    symDeriv_def]
  rw [coordinateDeriv_mul_complex hψ huc a, coordinateDeriv_ofReal (hu m) a]
  have hp := congrArg (fun v : Euc D ↦ v m) (partialDeriv_vol_smul_contra hΦ hJ a a)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp
  rw [hp, coordDeriv_apply_eq_partialDeriv
    (Curvilinear.differentiableAt_contravariantBasis hΦ hJ a) a m]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr
    (Curvilinear.volumeFactor_ne_zero (hΦ.differentiableAt (by norm_num)) hJ)]; ring

/-- Christoffel expansion of `canonMom`. -/
theorem canonMom_eq_christoffel (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D))
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) :
    canonMom hbar Φ a ψ q = (-Complex.I * (hbar : ℂ)) * (TauCeti.coordinateDeriv [a] ψ q +
        (((2⁻¹ * ∑ k : Fin D, Curvilinear.christoffelSecond Φ k a k q : ℝ) : ℂ) * ψ q)) := by
  rw [canonMom_def, symDeriv_def, show (2 * Curvilinear.volumeFactor Φ q)⁻¹ *
      Curvilinear.partialDeriv a (Curvilinear.volumeFactor Φ) q =
      2⁻¹ * ∑ k : Fin D, Curvilinear.christoffelSecond Φ k a k q from by
    rw [← Curvilinear.voss_weyl_identity hΦ hJ a]; ring]

/-- Hermiticity of the canonical scalar momentum operator `canonMom`. -/
theorem canonMom_hermitian (hbar : ℝ)
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {U : Set (EuclideanSpace ℝ (Fin D))}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U) (hJ : ∀ y ∈ U, Curvilinear.jacobianDet Φ y ≠ 0)
    (a : Fin D) {ψ χ : EuclideanSpace ℝ (Fin D) → ℂ} (hψ : ContDiffOn ℝ 1 ψ U)
    (hψ_supp : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) (hχ : ContDiffOn ℝ 1 χ U)
    (hχ_supp : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    curvilinearInner Φ U ψ (canonMom hbar Φ a χ) =
      curvilinearInner Φ U (canonMom hbar Φ a ψ) χ := by
  let B : (Euc D → ℂ) → Euc D → ℂ := fun f y ↦ (-Complex.I * (hbar : ℂ) * (((2 *
    Curvilinear.volumeFactor Φ y)⁻¹ * Curvilinear.partialDeriv a
      (Curvilinear.volumeFactor Φ) y : ℝ) : ℂ)) * f y
  have hdec : ∀ f y, canonMom hbar Φ a f y = naiveScalarMom hbar a f y + B f y := fun f y ↦ by
    simp only [canonMom_def, symDeriv_def, naiveScalarMom_def, B]; ring
  have hBc : ∀ {f : Euc D → ℂ}, ContinuousOn f U → ContinuousOn (B f) U := fun hf ↦
    (contOn_scalBreak hU hΦ hJ (-Complex.I * (hbar : ℂ) * 2⁻¹) a hf).congr fun _ _ ↦ by
      simp only [B, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, mul_inv]; ring
  have hIBP := curvilinearInner_naiveScalarMom_ibp hbar hU hΦ hJ a hψ hψ_supp hψU hχ hχ_supp hχU
  simp only [curvilinearInner_def, hdec, star_add, add_mul, mul_add] at hIBP ⊢
  refine int_hermitian_half_shift hU
    (intOn_scalL hU hΦ hJ hψ.continuousOn hψ_supp hψU (contOn_naiveScalar hbar hU a hχ))
    (intOn_scalR hU hΦ hJ hχ.continuousOn hχ_supp hχU (contOn_naiveScalar hbar hU a hψ))
    (intOn_scalL hU hΦ hJ hψ.continuousOn hψ_supp hψU (hBc hχ.continuousOn))
    (intOn_scalR hU hΦ hJ hχ.continuousOn hχ_supp hχU (hBc hψ.continuousOn))
    (intOn_scalR hU hΦ hJ hχ.continuousOn hχ_supp hχU
      (contOn_scalBreak hU hΦ hJ (-Complex.I * (hbar : ℂ)) a hψ.continuousOn)) hIBP fun y _ ↦ ?_
  simp only [B, Complex.star_def, map_mul, map_neg, map_inv₀, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofNat, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]; ring

/-- Symmetrized operator expansion of `momVec` over all coordinate directions. -/
theorem momVec_eq_sum_symVecScalarOp (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (ψ : EuclideanSpace ℝ (Fin D) → ℂ)
    (q : EuclideanSpace ℝ (Fin D)) (hΦ : ContDiffAt ℝ 2 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (hψ : DifferentiableAt ℝ ψ q) :
    momVec hbar Φ ψ q = ∑ i : Fin D, symVecScalarOp
      (fun y ↦ toComplexVec (Curvilinear.contravariantBasis Φ i y)) (canonMom hbar Φ i) ψ q :=
  (sum_hermitianMomVecComp_eq_momVec hbar ψ hΦ hJ).symm.trans <|
    Finset.sum_congr rfl fun i _ ↦ hermitianMomVecComp_eq_symVecScalarOp hbar Φ i ψ q hΦ hJ hψ

/-- Exact contraction of `u_a` with `hermitianMomVecComp hbar Φ b ψ`. -/
theorem complexDot_covariant_hermitianMomVecComp (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a b : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D))
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) :
    (complexDot (toComplexVec (Curvilinear.covariantBasis Φ a q))
        (hermitianMomVecComp hbar Φ b ψ q) =
      complexDot (hermitianMomVecComp hbar Φ b ψ q)
        (toComplexVec (Curvilinear.covariantBasis Φ a q))) ∧
    (complexDot (toComplexVec (Curvilinear.covariantBasis Φ a q))
        (hermitianMomVecComp hbar Φ b ψ q) =
      (-Complex.I * (hbar : ℂ)) *
        ((if a = b then TauCeti.coordinateDeriv [b] ψ q +
            (((2⁻¹ * ∑ k : Fin D, Curvilinear.christoffelSecond Φ k b k q : ℝ) : ℂ) * ψ q)
          else 0) - (((2⁻¹ * Curvilinear.christoffelSecond Φ b b a q : ℝ) : ℂ) * ψ q))) := by
  refine ⟨complexDot_comm _ _, ?_⟩
  rw [hermitianMomVecComp_christoffel hbar Φ b ψ q hΦ hJ, sub_eq_add_neg, ← neg_smul]
  simp only [complexDot_smul_right, complexDot_add_right, complexDot_sum_right,
    complexDot_toComplexVec, Curvilinear.inner_covariantBasis_contravariantBasis
      (hΦ.differentiableAt (by norm_num)) hJ a, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, mul_ite, mul_one, mul_zero, sum_ite_left_eq]
  congr 1; by_cases hab : a = b <;> simp [hab, Complex.ofReal_mul] <;> ring

/-- Contraction of `u_a` with `momVec` gives `-i ħ ∂_a ψ`. -/
theorem complexDot_covariant_momVec (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D))
    (hΦ : DifferentiableAt ℝ Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) :
    complexDot (toComplexVec (Curvilinear.covariantBasis Φ a q)) (momVec hbar Φ ψ q) =
      (-Complex.I * (hbar : ℂ)) * TauCeti.coordinateDeriv [a] ψ q := by
  simp only [momVec_def, naiveMomVecComp_def, complexDot_sum_right, complexDot_smul_right,
    complexDot_toComplexVec, Curvilinear.inner_covariantBasis_contravariantBasis hΦ hJ a,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one, mul_zero,
    sum_ite_left_eq]

private lemma complexDot_cov_contra {Φ : Euc D → Euc D} {q : Euc D}
    (hΦ : DifferentiableAt ℝ Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (a c : Fin D) :
    ∑ m : Fin D, (Curvilinear.covariantBasis Φ a q m : ℂ) *
        (Curvilinear.contravariantBasis Φ c q m : ℂ) = if a = c then 1 else 0 := by
  have h := congrArg Complex.ofReal (Curvilinear.inner_covariantBasis_contravariantBasis hΦ hJ a c)
  rw [← complexDot_toComplexVec, complexDot_def] at h
  simpa only [toComplexVec_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero] using h

private lemma sum_deriv_cov_mul_contra {Φ : Euc D → Euc D} {ψ : Euc D → ℂ} {q : Euc D}
    (hΦ : ContDiffAt ℝ 2 Φ q) (hJ : Curvilinear.jacobianDet Φ q ≠ 0)
    (hψ : DifferentiableAt ℝ ψ q) (a b : Fin D) :
    ∑ m : Fin D, TauCeti.coordinateDeriv [b]
        (fun y ↦ (Curvilinear.covariantBasis Φ a y m : ℂ) * ψ y) q *
        (Curvilinear.contravariantBasis Φ b q m : ℂ) =
      (if a = b then TauCeti.coordinateDeriv [b] ψ q else 0) +
        (Curvilinear.christoffelSecond Φ b b a q : ℂ) * ψ q := by
  have hterm : ∀ m : Fin D, TauCeti.coordinateDeriv [b]
      (fun y ↦ (Curvilinear.covariantBasis Φ a y m : ℂ) * ψ y) q *
      (Curvilinear.contravariantBasis Φ b q m : ℂ) = (Curvilinear.partialDeriv b
        (fun y ↦ Curvilinear.covariantBasis Φ a y m) q : ℂ) *
        (Curvilinear.contravariantBasis Φ b q m : ℂ) * ψ q + TauCeti.coordinateDeriv [b] ψ q *
        ((Curvilinear.covariantBasis Φ a q m : ℂ) *
          (Curvilinear.contravariantBasis Φ b q m : ℂ)) := fun m ↦ by
    have hu : DifferentiableAt ℝ (fun y ↦ Curvilinear.covariantBasis Φ a y m) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp q
        (Curvilinear.differentiableAt_covariantBasis hΦ a)
    rw [coordinateDeriv_ofReal_mul hu hψ b]; ring
  have hdot2 : ∑ m : Fin D, (Curvilinear.partialDeriv b (fun y ↦
      Curvilinear.covariantBasis Φ a y m) q : ℂ) * (Curvilinear.contravariantBasis Φ b q m : ℂ) =
      (Curvilinear.christoffelSecond Φ b b a q : ℂ) := by
    rw [Curvilinear.christoffelSecond_def, real_inner_comm, PiLp.inner_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, coordDeriv_apply_eq_partialDeriv
      (Curvilinear.differentiableAt_covariantBasis hΦ a) b m, Complex.ofReal_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [complexDot_cov_contra (hΦ.differentiableAt (by norm_num)) hJ a b, hdot2, mul_ite, mul_one,
    mul_zero, add_comm]

/-- Symmetrized covariant projection of a single Hermitian vector momentum component onto `u_a`,
yielding `canonMom` when `a = b` and `0` when `a ≠ b`. -/
theorem symDotProj_covariant_hermitianMomVecComp (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a b : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (hΦ : ContDiffAt ℝ 2 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (hψ : DifferentiableAt ℝ ψ q) :
    symDotProj (fun y ↦ toComplexVec (Curvilinear.covariantBasis Φ a y))
      (hermitianMomVecComp hbar Φ b) ψ q = if a = b then canonMom hbar Φ a ψ q else 0 := by
  rw [symDotProj_def, (complexDot_covariant_hermitianMomVecComp hbar Φ a b ψ q hΦ hJ).2]
  have hterm : ∀ m : Fin D, hermitianMomVecComp hbar Φ b
      (fun y ↦ toComplexVec (Curvilinear.covariantBasis Φ a y) m * ψ y) q m =
      (-Complex.I * (hbar : ℂ)) * (TauCeti.coordinateDeriv [b]
        (fun y ↦ (Curvilinear.covariantBasis Φ a y m : ℂ) * ψ y) q *
          (Curvilinear.contravariantBasis Φ b q m : ℂ) +
        ((2⁻¹ * ∑ k : Fin D, Curvilinear.christoffelSecond Φ k b k q : ℝ) : ℂ) * ψ q *
          ((Curvilinear.covariantBasis Φ a q m : ℂ) *
            (Curvilinear.contravariantBasis Φ b q m : ℂ)) -
        (2⁻¹ : ℂ) * ψ q * ∑ k : Fin D, (Curvilinear.christoffelSecond Φ b b k q : ℂ) *
          ((Curvilinear.covariantBasis Φ a q m : ℂ) *
            (Curvilinear.contravariantBasis Φ k q m : ℂ))) := fun m ↦ by
    rw [hermitianMomVecComp_christoffel hbar Φ b _ q hΦ hJ]
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
      euclideanSpaceC_sum_apply, toComplexVec_apply, Finset.mul_sum]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun m k ↦ (Curvilinear.christoffelSecond Φ b b k q : ℂ) *
    ((Curvilinear.covariantBasis Φ a q m : ℂ) * (Curvilinear.contravariantBasis Φ k q m : ℂ)))]
  simp_rw [← Finset.mul_sum, complexDot_cov_contra (hΦ.differentiableAt (by norm_num)) hJ a,
    sum_deriv_cov_mul_contra hΦ hJ hψ a b, mul_ite, mul_one, mul_zero, sum_ite_left_eq]
  by_cases hab : a = b
  · subst hab; simp [canonMom_eq_christoffel hbar Φ a ψ q hΦ hJ, Complex.ofReal_mul]; ring
  · simp [hab, Complex.ofReal_mul]; ring

/-- Symmetrized projection of `naiveMomVecComp` onto `u_a` for fixed `a, b : Fin D`. -/
theorem symDotProj_covariant_naiveMomVecComp (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a b : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (hΦ : ContDiffAt ℝ 2 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (hψ : DifferentiableAt ℝ ψ q) :
    symDotProj (fun y ↦ toComplexVec (Curvilinear.covariantBasis Φ a y))
      (naiveMomVecComp hbar Φ b) ψ q = (-Complex.I * (hbar : ℂ)) *
        ((if a = b then TauCeti.coordinateDeriv [b] ψ q else 0) +
          (2⁻¹ : ℂ) * (Curvilinear.christoffelSecond Φ b b a q : ℂ) * ψ q) := by
  have hc1 : complexDot (toComplexVec (Curvilinear.covariantBasis Φ a q))
      (naiveMomVecComp hbar Φ b ψ q) =
      (-Complex.I * (hbar : ℂ)) * (if a = b then TauCeti.coordinateDeriv [b] ψ q else 0) := by
    rw [naiveMomVecComp_def, complexDot_smul_right, complexDot_smul_right,
      complexDot_toComplexVec, Curvilinear.inner_covariantBasis_contravariantBasis
        (hΦ.differentiableAt (by norm_num)) hJ a]
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_ite,
      mul_one, mul_zero]
  have hc2 : ∑ m : Fin D, naiveMomVecComp hbar Φ b
      (fun y ↦ toComplexVec (Curvilinear.covariantBasis Φ a y) m * ψ y) q m =
      (-Complex.I * (hbar : ℂ)) * ((if a = b then TauCeti.coordinateDeriv [b] ψ q else 0) +
        (Curvilinear.christoffelSecond Φ b b a q : ℂ) * ψ q) := by
    simp_rw [naiveMomVecComp_apply, toComplexVec_apply, ← Finset.mul_sum,
      sum_deriv_cov_mul_contra hΦ hJ hψ a b]
  rw [symDotProj_def, hc1, hc2]; ring

/-- Diagonal projection of `hermitianMomVecComp` onto `u_a` recovers `canonMom`. -/
theorem canonMom_eq_symDotProj_hermitianMomVecComp (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (hΦ : ContDiffAt ℝ 2 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (hψ : DifferentiableAt ℝ ψ q) :
    canonMom hbar Φ a ψ q = symDotProj (fun y ↦ toComplexVec (Curvilinear.covariantBasis Φ a y))
      (hermitianMomVecComp hbar Φ a) ψ q := by
  rw [symDotProj_covariant_hermitianMomVecComp hbar Φ a a ψ q hΦ hJ hψ]; simp

/-- Summed symmetrized covariant projection over `hermitianMomVecComp` recovering `canonMom`. -/
theorem canonMom_eq_sum_symDotProj_hermitianMomVecComp (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (hΦ : ContDiffAt ℝ 2 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (hψ : DifferentiableAt ℝ ψ q) :
    canonMom hbar Φ a ψ q = ∑ b : Fin D, symDotProj
      (fun y ↦ toComplexVec (Curvilinear.covariantBasis Φ a y))
      (hermitianMomVecComp hbar Φ b) ψ q := by
  simp [symDotProj_covariant_hermitianMomVecComp hbar Φ a _ ψ q hΦ hJ hψ]

/-- Summed symmetrized covariant projection over `naiveMomVecComp` recovering `canonMom`. -/
theorem canonMom_eq_sum_symDotProj_naiveMomVecComp (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (hΦ : ContDiffAt ℝ 2 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (hψ : DifferentiableAt ℝ ψ q) :
    canonMom hbar Φ a ψ q = ∑ b : Fin D, symDotProj
      (fun y ↦ toComplexVec (Curvilinear.covariantBasis Φ a y))
      (naiveMomVecComp hbar Φ b) ψ q := by
  simp_rw [symDotProj_covariant_naiveMomVecComp hbar Φ a _ ψ q hΦ hJ hψ, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  have h2 : ∑ b : Fin D, (2⁻¹ : ℂ) * (Curvilinear.christoffelSecond Φ b b a q : ℂ) * ψ q =
      (((2⁻¹ * ∑ k : Fin D, Curvilinear.christoffelSecond Φ k a k q : ℝ) : ℂ) * ψ q) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [Curvilinear.christoffelSecond_symm hΦ b b a, Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [canonMom_eq_christoffel hbar Φ a ψ q hΦ hJ]; congr 1
  exact congrArg₂ (· + ·) (sum_ite_left_eq a (fun b ↦ TauCeti.coordinateDeriv [b] ψ q)).symm h2.symm

/-- Symmetrized covariant projection of `momVec` onto `u_a` recovers `canonMom`. -/
theorem canonMom_eq_symDotProj_momVec (hbar : ℝ)
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (a : Fin D)
    (ψ : EuclideanSpace ℝ (Fin D) → ℂ) (q : EuclideanSpace ℝ (Fin D)) (hΦ : ContDiffAt ℝ 2 Φ q)
    (hJ : Curvilinear.jacobianDet Φ q ≠ 0) (hψ : DifferentiableAt ℝ ψ q) :
    canonMom hbar Φ a ψ q = symDotProj (fun y ↦ toComplexVec (Curvilinear.covariantBasis Φ a y))
      (momVec hbar Φ) ψ q := by
  rw [canonMom_eq_sum_symDotProj_naiveMomVecComp hbar Φ a ψ q hΦ hJ hψ, symDotProj_def]
  simp_rw [symDotProj_def, ← Finset.mul_sum, Finset.sum_add_distrib]; congr 1; congr 1
  · rw [momVec_def, complexDot_sum_right]
  · simp_rw [momVec_def, euclideanSpaceC_sum_apply]; exact Finset.sum_comm

end SymmetrizationAndProjections

end Papers.arxiv_2606_24572

end
