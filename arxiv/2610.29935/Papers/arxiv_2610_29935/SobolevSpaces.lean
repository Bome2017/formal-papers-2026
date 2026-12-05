module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Lp

/-!
# Periodic Sobolev Spaces and Fourier Projectors

This module establishes the periodic Sobolev spaces and Fourier projectors used in the
formalization of `arXiv:2610.29935` on $\mathbb{T} = \mathbb{R}/(2\pi\mathbb{Z})$ with
normalized Haar measure $(2\pi)^{-1} dx$, built directly on `TauCeti.CircleSobolev s ℂ`
(isometrically isomorphic at $s = 0$ to `Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))`
via `TauCeti.CircleSobolev.toLpₗᵢ`):

* `HSpace s := TauCeti.CircleSobolev s ℂ`, real-valued subspace `RealHSpace s`
  ($\hat f(-n) = \overline{\hat f(n)}$), and mean-zero real subspace `RealHSpaceZero s`
  ($\hat f(0) = 0$), equipped with complete separable real Hilbert space structures.
* `projNonzero`, `projNonzeroReal` ($\mathbf{P}_{\ne 0}$) and Dirichlet projectors
  `dirichletProj`, `dirichletProjReal`, `dirichletProjRealZero` ($\mathbf{P}_N$), with strong
  convergence and uniform-on-compact-time tail convergence.

## Main declarations

* `Papers.arxiv_2610_29935.HSpace`, `Papers.arxiv_2610_29935.RealHSpace`,
  `Papers.arxiv_2610_29935.RealHSpaceZero`, `Papers.arxiv_2610_29935.zeroMeanSubmodule`.
* `Papers.arxiv_2610_29935.projNonzero`, `Papers.arxiv_2610_29935.dirichletProj`,
  `Papers.arxiv_2610_29935.dirichletProjReal`, `Papers.arxiv_2610_29935.dirichletProjRealZero`,
  `Papers.arxiv_2610_29935.tendsto_sSup_norm_sub_dirichletProjRealZero`.

## Source correspondence

* Section 2.1 of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Periodic Sobolev Spaces and Real-Valued Subspaces -/

/-- The complex periodic Sobolev space $H^s(\mathbb{T})$ on $\mathbb{T} =
\mathbb{R}/(2\pi\mathbb{Z})$ modeled by `TauCeti.CircleSobolev s ℂ`, with
$\|f\|_{H^s}^2 = \sum_{n \in \mathbb{Z}} (1 + |n|)^{2s} |\hat f(n)|^2$. At $s = 0$, this is
isometric to $L^2(\mathbb{T})$ with normalized Haar measure via
`TauCeti.CircleSobolev.toLpₗᵢ (2 * Real.pi)`. -/
abbrev HSpace (s : ℝ) : Type := TauCeti.CircleSobolev s ℂ

/-- Zero-mean predicate on $H^s(\mathbb{T})$: $\hat f(0) = 0$. -/
def HasZeroMean {s : ℝ} (f : HSpace s) : Prop := f.coeff 0 = 0

/-- Reality predicate on $H^s(\mathbb{T})$: $\hat f(-n) = \overline{\hat f(n)}$ for all $n$. -/
def IsRealValued {s : ℝ} (f : HSpace s) : Prop := ∀ n : ℤ, f.coeff (-n) = star (f.coeff n)

theorem hasZeroMean_def {s : ℝ} (f : HSpace s) : HasZeroMean f = (f.coeff 0 = 0) := rfl
@[simp, grind =] theorem hasZeroMean_iff {s : ℝ} (f : HSpace s) :
    HasZeroMean f ↔ f.coeff 0 = 0 := Iff.rfl

theorem isRealValued_def {s : ℝ} (f : HSpace s) :
    IsRealValued f = (∀ n : ℤ, f.coeff (-n) = star (f.coeff n)) := rfl
@[simp, grind =] theorem isRealValued_iff {s : ℝ} (f : HSpace s) :
    IsRealValued f ↔ ∀ n : ℤ, f.coeff (-n) = star (f.coeff n) := Iff.rfl

/-- Real-valued periodic Sobolev space $H^s(\mathbb{T}; \mathbb{R})$ as the closed real Hilbert
subspace of `HSpace s` consisting of functions with Hermitian-symmetric Fourier coefficients
$\hat f(-n) = \overline{\hat f(n)}$. -/
@[ext]
structure RealHSpace (s : ℝ) where
  /-- Underlying element of `TauCeti.CircleSobolev s ℂ`. -/
  toSob : HSpace s
  /-- Hermitian symmetry $\hat f(-n) = \overline{\hat f(n)}$ characterizing real-valuedness. -/
  isReal : IsRealValued toSob

namespace RealHSpace

variable {s t : ℝ}

/-- The $n$-th complex Fourier coefficient $\hat f(n)$ of $f \in H^s(\mathbb{T}; \mathbb{R})$. -/
def coeff (f : RealHSpace s) (n : ℤ) : ℂ := f.toSob.coeff n

@[grind =] theorem coeff_apply (f : RealHSpace s) (n : ℤ) :
    f.coeff n = f.toSob.coeff n := rfl

theorem coeff_neg (f : RealHSpace s) (n : ℤ) : f.coeff (-n) = star (f.coeff n) := f.isReal n

theorem toSob_injective : Function.Injective (toSob : RealHSpace s → HSpace s) :=
  fun _ _ h ↦ RealHSpace.ext h

instance : Zero (RealHSpace s) := ⟨⟨0, fun n ↦ by simp⟩⟩

instance : Add (RealHSpace s) :=
  ⟨fun f g ↦ ⟨f.toSob + g.toSob, fun n ↦ by
    simp only [TauCeti.CircleSobolev.coeff_add, Pi.add_apply, f.isReal n, g.isReal n, star_add]⟩⟩

instance : Neg (RealHSpace s) :=
  ⟨fun f ↦ ⟨-f.toSob, fun n ↦ by
    simp only [TauCeti.CircleSobolev.coeff_neg, Pi.neg_apply, f.isReal n, star_neg]⟩⟩

instance : Sub (RealHSpace s) :=
  ⟨fun f g ↦ ⟨f.toSob - g.toSob, fun n ↦ by
    simp only [TauCeti.CircleSobolev.coeff_sub, Pi.sub_apply, f.isReal n, g.isReal n, star_sub]⟩⟩

instance : SMul ℝ (RealHSpace s) :=
  ⟨fun r f ↦ ⟨(r : ℂ) • f.toSob, fun n ↦ by
    simp only [TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, f.isReal n,
      star_mul', Complex.star_def, Complex.conj_ofReal]⟩⟩

instance : SMul ℕ (RealHSpace s) := ⟨fun n f ↦ (n : ℝ) • f⟩
instance : SMul ℤ (RealHSpace s) := ⟨fun n f ↦ (n : ℝ) • f⟩

@[simp] theorem toSob_zero : (0 : RealHSpace s).toSob = 0 := rfl
@[simp] theorem toSob_add (f g : RealHSpace s) : (f + g).toSob = f.toSob + g.toSob := rfl
@[simp] theorem toSob_neg (f : RealHSpace s) : (-f).toSob = -f.toSob := rfl
@[simp] theorem toSob_sub (f g : RealHSpace s) : (f - g).toSob = f.toSob - g.toSob := rfl
@[simp] theorem toSob_smul (r : ℝ) (f : RealHSpace s) : (r • f).toSob = (r : ℂ) • f.toSob := rfl

@[simp] theorem coeff_zero (n : ℤ) : (0 : RealHSpace s).coeff n = 0 := rfl
@[simp] theorem coeff_add (f g : RealHSpace s) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl
@[simp] theorem coeff_neg_fn (f : RealHSpace s) (n : ℤ) : (-f).coeff n = -f.coeff n := rfl
@[simp] theorem coeff_sub (f g : RealHSpace s) (n : ℤ) :
    (f - g).coeff n = f.coeff n - g.coeff n := rfl
@[simp] theorem coeff_smul (r : ℝ) (f : RealHSpace s) (n : ℤ) :
    (r • f).coeff n = (r : ℂ) * f.coeff n := rfl

instance : AddCommGroup (RealHSpace s) :=
  toSob_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ by
      change ((n : ℝ) : ℂ) • f.toSob = n • f.toSob
      rw [Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul])
    (fun f n ↦ by
      change ((n : ℝ) : ℂ) • f.toSob = n • f.toSob
      rw [Complex.ofReal_intCast, Int.cast_smul_eq_zsmul])

instance : Module ℝ (RealHSpace s) :=
  toSob_injective.module ℝ
    { toFun := toSob, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun r f ↦ by
      change (r : ℂ) • f.toSob = r • f.toSob
      exact Complex.coe_smul r f.toSob)

/-- Real-linear embedding `RealHSpace s →ₗ[ℝ] HSpace s`. -/
def toSobₗ : RealHSpace s →ₗ[ℝ] HSpace s where
  toFun := toSob
  map_add' _ _ := rfl
  map_smul' r f := by
    change (r : ℂ) • f.toSob = r • f.toSob
    exact Complex.coe_smul r f.toSob

instance : Norm (RealHSpace s) := ⟨fun f ↦ ‖f.toSob‖⟩
instance : Dist (RealHSpace s) := ⟨fun f g ↦ dist f.toSob g.toSob⟩

instance : NormedAddCommGroup (RealHSpace s) where
  dist_self x := dist_self x.toSob
  dist_comm x y := dist_comm x.toSob y.toSob
  dist_triangle x y z := dist_triangle x.toSob y.toSob z.toSob
  eq_of_dist_eq_zero h := RealHSpace.ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.toSob y.toSob = ‖-x.toSob + y.toSob‖
    rw [dist_eq_norm, neg_add_eq_sub, norm_sub_rev]

@[simp] theorem norm_toSob (f : RealHSpace s) : ‖f.toSob‖ = ‖f‖ := rfl

instance : NormedSpace ℝ (RealHSpace s) where
  norm_smul_le r f := by
    change ‖(r : ℂ) • f.toSob‖ ≤ ‖r‖ * ‖f.toSob‖
    rw [norm_smul, Complex.norm_real]

instance : Inner ℝ (RealHSpace s) :=
  ⟨fun f g ↦ (inner ℂ f.toSob g.toSob).re⟩

theorem inner_def (f g : RealHSpace s) :
    inner ℝ f g = (inner ℂ f.toSob g.toSob).re := rfl

private theorem hasSum_inner_complex (f g : RealHSpace s) :
    HasSum (fun n : ℤ ↦
      ((TauCeti.CircleSobolev.weight (2 * s) n : ℝ) : ℂ) *
        (star (f.coeff n) * g.coeff n)) (inner ℂ f.toSob g.toSob) := by
  convert TauCeti.CircleSobolev.hasSum_inner f.toSob g.toSob using 1
  ext n
  simp [RCLike.inner_apply, mul_comm, coeff]

private theorem inner_im_eq_zero (f g : RealHSpace s) :
    (inner ℂ f.toSob g.toSob).im = 0 := by
  have hconj : star (inner ℂ f.toSob g.toSob) = inner ℂ f.toSob g.toSob := by
    have hsum := hasSum_inner_complex f g
    have hsum' : HasSum (fun n : ℤ ↦
        star (((TauCeti.CircleSobolev.weight (2 * s) n : ℝ) : ℂ) *
          (star (f.coeff n) * g.coeff n))) (star (inner ℂ f.toSob g.toSob)) :=
      hsum.map (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toAddMonoidHom Complex.conjCLE.continuous
    have hneg : HasSum (fun n : ℤ ↦
        ((TauCeti.CircleSobolev.weight (2 * s) (-n) : ℝ) : ℂ) *
          (star (f.coeff (-n)) * g.coeff (-n))) (inner ℂ f.toSob g.toSob) :=
      (Equiv.neg ℤ).hasSum_iff.2 hsum
    refine hsum'.unique (hneg.congr_fun fun n ↦ ?_)
    rw [TauCeti.CircleSobolev.weight_neg_right, f.coeff_neg n, g.coeff_neg n,
      star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
  exact Complex.conj_eq_iff_im.1 hconj

theorem inner_complex_eq_ofReal (f g : RealHSpace s) :
    inner ℂ f.toSob g.toSob = ((inner ℝ f g : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [inner_def]
  · simp [inner_im_eq_zero]

instance : InnerProductSpace ℝ (RealHSpace s) where
  norm_sq_eq_re_inner x := by
    change ‖x.toSob‖ ^ 2 = (inner ℂ x.toSob x.toSob).re
    exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x.toSob
  conj_inner_symm x y := by
    simp only [inner_def, starRingEnd_apply, star_trivial]
    have h := congr_arg Complex.re (inner_conj_symm (𝕜 := ℂ) x.toSob y.toSob)
    rw [Complex.conj_re] at h
    exact h
  add_left x y z := by
    simp [inner_def, inner_add_left]
  smul_left x y r := by
    rw [inner_def, toSob_smul, inner_smul_left, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, inner_def]
    simp

/-- Continuous real-linear isometric embedding `RealHSpace s →ₗᵢ[ℝ] HSpace s`. -/
def toSobₗᵢ : RealHSpace s →ₗᵢ[ℝ] HSpace s where
  toLinearMap := toSobₗ
  norm_map' _ := rfl

private theorem isClosed_range_toSob : IsClosed (Set.range (toSob : RealHSpace s → HSpace s)) := by
  have hrange : Set.range (toSob : RealHSpace s → HSpace s) =
      ⋂ n : ℤ, {f : HSpace s | TauCeti.CircleSobolev.coeffCLM (-n) f =
        Complex.conjCLE (TauCeti.CircleSobolev.coeffCLM n f)} := by
    ext f
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq,
      TauCeti.CircleSobolev.coeffCLM_apply]
    constructor
    · rintro ⟨g, rfl⟩ n; exact g.isReal n
    · intro h; exact ⟨⟨f, h⟩, rfl⟩
  rw [hrange]
  refine isClosed_iInter fun n ↦ isClosed_eq
    (TauCeti.CircleSobolev.coeffCLM (-n)).continuous
    (Complex.conjCLE.continuous.comp (TauCeti.CircleSobolev.coeffCLM n).continuous)

instance : CompleteSpace (RealHSpace s) := by
  rw [completeSpace_iff_isComplete_univ]
  have hisom := toSobₗᵢ (s := s).isometry.isUniformInducing
  rw [← hisom.isComplete_iff, Set.image_univ]
  exact (isClosed_range_toSob (s := s)).isComplete

/-- Exact squared-norm `tsum` identity on `RealHSpace s`. -/
theorem hasSum_norm_sq (f : RealHSpace s) :
    HasSum (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖f.coeff n‖ ^ 2) (‖f‖ ^ 2) :=
  TauCeti.CircleSobolev.hasSum_norm_sq f.toSob

theorem norm_sq_eq_tsum (f : RealHSpace s) :
    ‖f‖ ^ 2 = ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n * ‖f.coeff n‖ ^ 2 :=
  (hasSum_norm_sq f).tsum_eq.symm

theorem hasSum_inner (f g : RealHSpace s) :
    HasSum (fun n : ℤ ↦
      TauCeti.CircleSobolev.weight (2 * s) n * (star (f.coeff n) * g.coeff n).re)
      (inner ℝ f g) := by
  have hre := (hasSum_inner_complex f g).map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
  refine hre.congr_fun fun n ↦ ?_
  change _ = (((TauCeti.CircleSobolev.weight (2 * s) n : ℝ) : ℂ) *
    (star (f.coeff n) * g.coeff n)).re
  simp [Complex.mul_re]

theorem inner_eq_tsum (f g : RealHSpace s) :
    inner ℝ f g =
      ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n * (star (f.coeff n) * g.coeff n).re :=
  (hasSum_inner f g).tsum_eq.symm

/-- Contractive inclusion $H^s(\mathbb{T}; \mathbb{R}) \hookrightarrow H^t(\mathbb{T}; \mathbb{R})$
for $t \le s$. -/
def inclusion (hts : t ≤ s) : RealHSpace s →L[ℝ] RealHSpace t :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨TauCeti.CircleSobolev.inclusion hts f.toSob, fun n ↦ by
        simp only [TauCeti.CircleSobolev.coeff_inclusion]
        exact f.isReal n⟩
      map_add' := fun f g ↦ RealHSpace.ext (map_add (TauCeti.CircleSobolev.inclusion hts) _ _)
      map_smul' := fun r f ↦ RealHSpace.ext (by
        change (TauCeti.CircleSobolev.inclusion hts) ((r : ℂ) • f.toSob) =
          (r : ℂ) • (TauCeti.CircleSobolev.inclusion hts) f.toSob
        exact map_smul _ _ _) }
    1 fun f ↦ by
      rw [one_mul]
      exact TauCeti.CircleSobolev.norm_inclusion_le hts f.toSob

@[simp] theorem coeff_inclusion (hts : t ≤ s) (f : RealHSpace s) (n : ℤ) :
    (inclusion hts f).coeff n = f.coeff n := by
  change (TauCeti.CircleSobolev.inclusion hts f.toSob).coeff n = f.toSob.coeff n
  simp

/-- Continuous evaluation of the $n$-th Fourier coefficient as an $\mathbb{R}$-linear map. -/
def coeffCLM (n : ℤ) : RealHSpace s →L[ℝ] ℂ :=
  ((TauCeti.CircleSobolev.coeffCLM (s := s) (E := ℂ) n).restrictScalars ℝ).comp
    toSobₗᵢ.toContinuousLinearMap

@[simp] theorem coeffCLM_apply (n : ℤ) (f : RealHSpace s) :
    coeffCLM n f = f.coeff n := by
  simp [coeffCLM, toSobₗᵢ, toSobₗ, coeff]

end RealHSpace

/-- The closed real subspace $H^s_0(\mathbb{T}; \mathbb{R})$ of mean-zero functions
($\hat f(0) = 0$) inside `RealHSpace s`. -/
def zeroMeanSubmodule (s : ℝ) : Submodule ℝ (RealHSpace s) where
  carrier := {f : RealHSpace s | f.coeff 0 = 0}
  add_mem' {f g} hf hg := by
    change (f + g).coeff 0 = 0
    rw [RealHSpace.coeff_add, hf, hg, add_zero]
  zero_mem' := rfl
  smul_mem' r {f} hf := by
    change (r • f).coeff 0 = 0
    rw [RealHSpace.coeff_smul, hf, mul_zero]

theorem isClosed_zeroMeanSubmodule (s : ℝ) :
    IsClosed (zeroMeanSubmodule s : Set (RealHSpace s)) := by
  have heq : (zeroMeanSubmodule s : Set (RealHSpace s)) =
      {f : RealHSpace s | RealHSpace.coeffCLM 0 f = 0} := by
    ext f; simp [zeroMeanSubmodule]; rfl
  rw [heq]
  exact isClosed_eq (RealHSpace.coeffCLM (s := s) 0).continuous continuous_const

/-- Mean-zero real-valued periodic Sobolev space $H^s_0(\mathbb{T}; \mathbb{R})$. -/
abbrev RealHSpaceZero (s : ℝ) : Type := ↥(zeroMeanSubmodule s)

instance instCompleteSpaceRealHSpaceZero (s : ℝ) : CompleteSpace (RealHSpaceZero s) :=
  (isClosed_zeroMeanSubmodule s).completeSpace_coe

/-- Underlying `HSpace s` element of $f \in H^s_0(\mathbb{T}; \mathbb{R})$. -/
def RealHSpaceZero.toSob {s : ℝ} (f : RealHSpaceZero s) : HSpace s := f.1.toSob

/-- The $n$-th Fourier coefficient of $f \in H^s_0(\mathbb{T}; \mathbb{R})$. -/
def RealHSpaceZero.coeff {s : ℝ} (f : RealHSpaceZero s) (n : ℤ) : ℂ := f.1.coeff n

@[simp] theorem RealHSpaceZero.coeff_zero_mode {s : ℝ} (f : RealHSpaceZero s) :
    f.coeff 0 = 0 := f.2

theorem RealHSpaceZero.norm_coe {s : ℝ} (f : RealHSpaceZero s) :
    ‖f.1‖ = ‖f‖ := rfl

@[simp] theorem RealHSpaceZero.norm_toSob {s : ℝ} (f : RealHSpaceZero s) :
    ‖f.toSob‖ = ‖f‖ := rfl

theorem RealHSpaceZero.coeff_neg {s : ℝ} (f : RealHSpaceZero s) (n : ℤ) :
    f.coeff (-n) = star (f.coeff n) := f.1.coeff_neg n

@[simp] theorem RealHSpaceZero.coeff_zero {s : ℝ} (n : ℤ) :
    (0 : RealHSpaceZero s).coeff n = 0 := rfl

@[simp] theorem RealHSpaceZero.coeff_add {s : ℝ} (f g : RealHSpaceZero s) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl

@[simp] theorem RealHSpaceZero.coeff_sub {s : ℝ} (f g : RealHSpaceZero s) (n : ℤ) :
    (f - g).coeff n = f.coeff n - g.coeff n := rfl

@[simp] theorem RealHSpaceZero.coeff_smul {s : ℝ} (r : ℝ) (f : RealHSpaceZero s) (n : ℤ) :
    (r • f).coeff n = (r : ℂ) * f.coeff n := rfl

/-- Continuous evaluation of the $n$-th Fourier coefficient on `RealHSpaceZero s`. -/
def RealHSpaceZero.coeffCLM (s : ℝ) (n : ℤ) : RealHSpaceZero s →L[ℝ] ℂ :=
  (RealHSpace.coeffCLM n).comp (zeroMeanSubmodule s).subtypeL

@[simp] theorem RealHSpaceZero.coeffCLM_apply {s : ℝ} (n : ℤ) (f : RealHSpaceZero s) :
    RealHSpaceZero.coeffCLM s n f = f.coeff n := by
  simp [RealHSpaceZero.coeffCLM, RealHSpaceZero.coeff]

/-- Continuous embedding `RealHSpaceZero s →L[ℝ] RealHSpace s`. -/
def zeroMeanInclusion (s : ℝ) : RealHSpaceZero s →L[ℝ] RealHSpace s :=
  (zeroMeanSubmodule s).subtypeL

@[simp] theorem zeroMeanInclusion_apply {s : ℝ} (f : RealHSpaceZero s) :
    zeroMeanInclusion s f = f.1 := rfl

theorem norm_zeroMeanInclusion {s : ℝ} (f : RealHSpaceZero s) :
    ‖zeroMeanInclusion s f‖ = ‖f‖ := rfl

/-! ### Dirichlet Projector $\mathbf{P}_N$ and Mean-Zero Projector $\mathbf{P}_{\ne 0}$ -/

/-- Projection $\mathbf{P}_{\ne 0}$ onto non-zero spatial frequencies on `HSpace s`. -/
def projNonzero (s : ℝ) : HSpace s →L[ℂ] HSpace s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun n ↦ if n = 0 then 0 else f.coeff n,
          f.memℓp_weight_smul_coeff.mono' fun n ↦ by
            by_cases hn : n = 0
            · simp only [hn, ↓reduceIte, smul_zero, norm_zero, norm_nonneg]
            · simp only [hn, ↓reduceIte, le_rfl]⟩
      map_add' := fun f g ↦ TauCeti.CircleSobolev.ext (funext fun n ↦ by
        change (if n = 0 then 0 else (f + g).coeff n) =
          (if n = 0 then 0 else f.coeff n) + (if n = 0 then 0 else g.coeff n)
        split_ifs <;> simp)
      map_smul' := fun c f ↦ TauCeti.CircleSobolev.ext (funext fun n ↦ by
        change (if n = 0 then 0 else (c • f).coeff n) = c • (if n = 0 then 0 else f.coeff n)
        split_ifs <;> simp) }
    1 fun f ↦ by
      rw [one_mul]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      refine hasSum_le (fun n ↦ ?_) (TauCeti.CircleSobolev.hasSum_norm_sq _)
        (TauCeti.CircleSobolev.hasSum_norm_sq f)
      change TauCeti.CircleSobolev.weight (2 * s) n * ‖if n = 0 then 0 else f.coeff n‖ ^ 2 ≤ _
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]
        exact mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)
      · simp only [hn, ↓reduceIte, le_rfl]

@[simp] theorem coeff_projNonzero {s : ℝ} (f : HSpace s) (n : ℤ) :
    (projNonzero s f).coeff n = if n = 0 then 0 else f.coeff n := rfl

theorem norm_projNonzero_le {s : ℝ} (f : HSpace s) : ‖projNonzero s f‖ ≤ ‖f‖ := by
  have h : ‖projNonzero s‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖projNonzero s f‖ ≤ ‖projNonzero s‖ * ‖f‖ := (projNonzero s).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Mean-zero projection $\mathbf{P}_{\ne 0} : H^s(\mathbb{T}; \mathbb{R}) \to
H^s_0(\mathbb{T}; \mathbb{R})$. -/
def projNonzeroReal (s : ℝ) : RealHSpace s →L[ℝ] RealHSpaceZero s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨⟨projNonzero s f.toSob, fun n ↦ by
            by_cases hn : n = 0
            · simp [hn]
            · have hneg : -n ≠ 0 := neg_ne_zero.2 hn
              simp [hn, hneg, f.isReal n]⟩, by
          change (projNonzero s f.toSob).coeff 0 = 0
          simp⟩
      map_add' := fun f g ↦ Subtype.ext (RealHSpace.ext (map_add (projNonzero s) f.toSob g.toSob))
      map_smul' := fun r f ↦
        Subtype.ext (RealHSpace.ext (map_smul (projNonzero s) (r : ℂ) f.toSob)) }
    1 fun f ↦ by
      rw [one_mul]
      exact norm_projNonzero_le f.toSob

@[simp] theorem coeff_projNonzeroReal {s : ℝ} (f : RealHSpace s) (n : ℤ) :
    (projNonzeroReal s f).coeff n = if n = 0 then 0 else f.coeff n := rfl

theorem norm_projNonzeroReal_le {s : ℝ} (f : RealHSpace s) :
    ‖projNonzeroReal s f‖ ≤ ‖f‖ := norm_projNonzero_le f.toSob

/-- Dirichlet frequency projector $\mathbf{P}_N$ onto $\{|n| \le N\}$ on `HSpace s` (eq. (2.1)). -/
def dirichletProj (s : ℝ) (N : ℕ) : HSpace s →L[ℂ] HSpace s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun n ↦ if |n| ≤ (N : ℤ) then f.coeff n else 0,
          f.memℓp_weight_smul_coeff.mono' fun n ↦ by
            split_ifs
            · exact le_rfl
            · simp only [smul_zero, norm_zero, norm_nonneg]⟩
      map_add' := fun f g ↦ TauCeti.CircleSobolev.ext (funext fun n ↦ by
        change (if |n| ≤ (N : ℤ) then (f + g).coeff n else 0) =
          (if |n| ≤ (N : ℤ) then f.coeff n else 0) + (if |n| ≤ (N : ℤ) then g.coeff n else 0)
        split_ifs <;> simp)
      map_smul' := fun c f ↦ TauCeti.CircleSobolev.ext (funext fun n ↦ by
        change (if |n| ≤ (N : ℤ) then (c • f).coeff n else 0) =
          c • (if |n| ≤ (N : ℤ) then f.coeff n else 0)
        split_ifs <;> simp) }
    1 fun f ↦ by
      rw [one_mul]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      refine hasSum_le (fun n ↦ ?_) (TauCeti.CircleSobolev.hasSum_norm_sq _)
        (TauCeti.CircleSobolev.hasSum_norm_sq f)
      change TauCeti.CircleSobolev.weight (2 * s) n *
          ‖if |n| ≤ (N : ℤ) then f.coeff n else 0‖ ^ 2 ≤ _
      split_ifs
      · exact le_rfl
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        exact mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)

@[simp] theorem coeff_dirichletProj {s : ℝ} (N : ℕ) (f : HSpace s) (n : ℤ) :
    (dirichletProj s N f).coeff n = if |n| ≤ (N : ℤ) then f.coeff n else 0 := rfl

theorem norm_dirichletProj_le {s : ℝ} (N : ℕ) (f : HSpace s) :
    ‖dirichletProj s N f‖ ≤ ‖f‖ := by
  have h : ‖dirichletProj s N‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖dirichletProj s N f‖ ≤ ‖dirichletProj s N‖ * ‖f‖ := (dirichletProj s N).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Dirichlet projector $\mathbf{P}_N$ on `RealHSpace s`. -/
def dirichletProjReal (s : ℝ) (N : ℕ) : RealHSpace s →L[ℝ] RealHSpace s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨dirichletProj s N f.toSob, fun n ↦ by
        simp only [coeff_dirichletProj, abs_neg]
        split_ifs
        · exact f.isReal n
        · simp⟩
      map_add' := fun f g ↦ RealHSpace.ext (map_add (dirichletProj s N) f.toSob g.toSob)
      map_smul' := fun r f ↦ RealHSpace.ext (map_smul (dirichletProj s N) (r : ℂ) f.toSob) }
    1 fun f ↦ by
      rw [one_mul]
      exact norm_dirichletProj_le N f.toSob

@[simp] theorem coeff_dirichletProjReal {s : ℝ} (N : ℕ) (f : RealHSpace s) (n : ℤ) :
    (dirichletProjReal s N f).coeff n = if |n| ≤ (N : ℤ) then f.coeff n else 0 := rfl

theorem norm_dirichletProjReal_le {s : ℝ} (N : ℕ) (f : RealHSpace s) :
    ‖dirichletProjReal s N f‖ ≤ ‖f‖ := norm_dirichletProj_le N f.toSob

/-- Dirichlet projector $\mathbf{P}_N$ on `RealHSpaceZero s`. -/
def dirichletProjRealZero (s : ℝ) (N : ℕ) : RealHSpaceZero s →L[ℝ] RealHSpaceZero s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨dirichletProjReal s N f.1, by
        change (dirichletProjReal s N f.1).coeff 0 = 0
        rw [coeff_dirichletProjReal]
        split_ifs
        · exact f.2
        · rfl⟩
      map_add' := fun f g ↦ Subtype.ext (map_add (dirichletProjReal s N) f.1 g.1)
      map_smul' := fun r f ↦ Subtype.ext (map_smul (dirichletProjReal s N) r f.1) }
    1 fun f ↦ by
      rw [one_mul]
      exact norm_dirichletProjReal_le N f.1

@[simp] theorem coeff_dirichletProjRealZero {s : ℝ} (N : ℕ) (f : RealHSpaceZero s) (n : ℤ) :
    (dirichletProjRealZero s N f).coeff n = if |n| ≤ (N : ℤ) then f.coeff n else 0 := rfl

theorem norm_dirichletProjRealZero_le {s : ℝ} (N : ℕ) (f : RealHSpaceZero s) :
    ‖dirichletProjRealZero s N f‖ ≤ ‖f‖ := norm_dirichletProjReal_le N f.1

theorem norm_sub_dirichletProj_le {s : ℝ} (N : ℕ) (f : HSpace s) :
    ‖f - dirichletProj s N f‖ ≤ ‖f‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  refine hasSum_le (fun n ↦ ?_) (TauCeti.CircleSobolev.hasSum_norm_sq _)
    (TauCeti.CircleSobolev.hasSum_norm_sq f)
  change TauCeti.CircleSobolev.weight (2 * s) n *
      ‖f.coeff n - (if |n| ≤ (N : ℤ) then f.coeff n else 0)‖ ^ 2 ≤ _
  split_ifs
  · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    exact mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)
  · simp only [sub_zero, le_rfl]

theorem norm_sub_dirichletProj_anti {s : ℝ} {M N : ℕ} (hMN : M ≤ N) (f : HSpace s) :
    ‖f - dirichletProj s N f‖ ≤ ‖f - dirichletProj s M f‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  refine hasSum_le (fun n ↦ ?_) (TauCeti.CircleSobolev.hasSum_norm_sq _)
    (TauCeti.CircleSobolev.hasSum_norm_sq _)
  change TauCeti.CircleSobolev.weight (2 * s) n *
      ‖f.coeff n - (if |n| ≤ (N : ℤ) then f.coeff n else 0)‖ ^ 2 ≤
    TauCeti.CircleSobolev.weight (2 * s) n *
      ‖f.coeff n - (if |n| ≤ (M : ℤ) then f.coeff n else 0)‖ ^ 2
  have hMN' : (M : ℤ) ≤ (N : ℤ) := Int.ofNat_le.2 hMN
  by_cases hM : |n| ≤ (M : ℤ)
  · have hN : |n| ≤ (N : ℤ) := hM.trans hMN'
    simp [hM, hN]
  · by_cases hN : |n| ≤ (N : ℤ)
    · simp only [hN, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, hM, sub_zero]
      exact mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)
    · simp [hM, hN]

theorem tendsto_dirichletProj {s : ℝ} (f : HSpace s) :
    Tendsto (fun N : ℕ ↦ dirichletProj s N f) atTop (𝓝 f) := by
  have hsum : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖f.coeff n‖ ^ 2) :=
    (TauCeti.CircleSobolev.hasSum_norm_sq f).summable
  refine TauCeti.CircleSobolev.tendsto_of_tendsto_coeff hsum (fun n ↦ ?_)
    (Eventually.of_forall fun N n ↦ ?_)
  · refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n.natAbs, fun N hN ↦ ?_⟩)
    have habs : |n| ≤ (N : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.2 hN
    simp [habs]
  · rw [coeff_dirichletProj]
    split_ifs
    · rw [sub_self, norm_zero, mul_zero, zero_pow two_ne_zero]
      exact mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)
    · rw [zero_sub, norm_neg, mul_pow, sq (TauCeti.CircleSobolev.weight s n),
        ← TauCeti.CircleSobolev.weight_add, two_mul]

theorem tendsto_dirichletProjReal {s : ℝ} (f : RealHSpace s) :
    Tendsto (fun N : ℕ ↦ dirichletProjReal s N f) atTop (𝓝 f) :=
  RealHSpace.toSobₗᵢ.isometry.isUniformInducing.isInducing.tendsto_nhds_iff.2
    (tendsto_dirichletProj f.toSob)

theorem tendsto_dirichletProjRealZero {s : ℝ} (f : RealHSpaceZero s) :
    Tendsto (fun N : ℕ ↦ dirichletProjRealZero s N f) atTop (𝓝 f) :=
  tendsto_subtype_rng.2 (tendsto_dirichletProjReal f.1)

private theorem separableSpace_hSpace (s : ℝ) : TopologicalSpace.SeparableSpace (HSpace s) := by
  let emb : List (ℤ × ℚ × ℚ) → HSpace s := fun l ↦
    (l.map fun p ↦ TauCeti.CircleSobolev.single p.1 ((p.2.1 : ℂ) + (p.2.2 : ℂ) * Complex.I)).sum
  refine ⟨⟨Set.range emb, Set.countable_range emb, ?_⟩⟩
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (tendsto_dirichletProj f)) (ε / 2) (half_pos hε)
  have hNf : dist (dirichletProj s N f) f < ε / 2 := hN N le_rfl
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hIcard : 0 < (I.card : ℝ) := by
    have h0 : (0 : ℤ) ∈ I := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨0, h0⟩)
  have hq : ∀ n : ℤ, ∃ q : ℚ × ℚ,
      ‖((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) - f.coeff n‖ <
        ε / (2 * (I.card : ℝ) * (TauCeti.CircleSobolev.weight s n + 1)) := by
    intro n
    set δ := ε / (2 * (I.card : ℝ) * (TauCeti.CircleSobolev.weight s n + 1))
    have hw : 0 < TauCeti.CircleSobolev.weight s n + 1 := by
      linarith [TauCeti.CircleSobolev.weight_nonneg s n]
    have hδ : 0 < δ := by positivity
    obtain ⟨q₁, hq₁⟩ := exists_rat_near (f.coeff n).re (half_pos hδ)
    obtain ⟨q₂, hq₂⟩ := exists_rat_near (f.coeff n).im (half_pos hδ)
    refine ⟨(q₁, q₂), ?_⟩
    have hre : ‖((q₁ : ℝ) - (f.coeff n).re : ℂ)‖ < δ / 2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact (abs_lt.2 (by
        have := abs_lt.1 (show |(f.coeff n).re - q₁| < δ / 2 by simpa [Real.dist_eq] using hq₁)
        constructor <;> linarith))
    have him : ‖(((q₂ : ℝ) - (f.coeff n).im : ℂ) * Complex.I)‖ < δ / 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
      exact (abs_lt.2 (by
        have := abs_lt.1 (show |(f.coeff n).im - q₂| < δ / 2 by simpa [Real.dist_eq] using hq₂)
        constructor <;> linarith))
    have hdecomp : ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - f.coeff n =
        (((q₁ : ℝ) - (f.coeff n).re : ℂ)) + (((q₂ : ℝ) - (f.coeff n).im : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [hdecomp]
    calc ‖(((q₁ : ℝ) - (f.coeff n).re : ℂ)) + (((q₂ : ℝ) - (f.coeff n).im : ℂ) * Complex.I)‖
        ≤ ‖(((q₁ : ℝ) - (f.coeff n).re : ℂ))‖ +
            ‖(((q₂ : ℝ) - (f.coeff n).im : ℂ) * Complex.I)‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hre him
      _ = δ := add_halves δ
  choose q hq using hq
  let l : List (ℤ × ℚ × ℚ) := I.toList.map fun n ↦ (n, q n)
  refine ⟨emb l, ?_, ⟨l, rfl⟩⟩
  rw [Metric.mem_ball]
  have hemb : emb l = ∑ n ∈ I, TauCeti.CircleSobolev.single n
      (((q n).1 : ℂ) + ((q n).2 : ℂ) * Complex.I) := by
    simp only [emb, l, List.map_map, Function.comp_def]
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
  have hproj : dirichletProj s N f = ∑ n ∈ I, TauCeti.CircleSobolev.single n (f.coeff n) := by
    apply TauCeti.CircleSobolev.ext; funext m
    rw [coeff_dirichletProj]
    have hsum_coeff :
        (∑ n ∈ I, TauCeti.CircleSobolev.single (s := s) n (f.coeff n)).coeff m =
        ∑ n ∈ I, (TauCeti.CircleSobolev.single (s := s) n (f.coeff n)).coeff m := by
      have h := map_sum (TauCeti.CircleSobolev.coeffCLM (s := s) m)
        (fun n ↦ TauCeti.CircleSobolev.single (s := s) n (f.coeff n)) I
      simp only [TauCeti.CircleSobolev.coeffCLM_apply] at h
      exact h
    rw [hsum_coeff]
    by_cases hm : m ∈ I
    · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [TauCeti.CircleSobolev.coeff_single, hkm])
        (fun h ↦ absurd hm h)]
      have habs : |m| ≤ (N : ℤ) := abs_le.2 (Finset.mem_Icc.1 hm)
      simp [habs, TauCeti.CircleSobolev.coeff_single]
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        have hkm : k ≠ m := fun h ↦ hm (h ▸ hk)
        simp [TauCeti.CircleSobolev.coeff_single, hkm]]
      have hnot : ¬ |m| ≤ (N : ℤ) := fun h ↦ hm (Finset.mem_Icc.2 (abs_le.1 h))
      simp [hnot]
  have hdiff : dist (emb l) (dirichletProj s N f) < ε / 2 := by
    rw [dist_eq_norm, hemb, hproj, ← Finset.sum_sub_distrib]
    calc ‖∑ n ∈ I, (TauCeti.CircleSobolev.single n (((q n).1 : ℂ) + ((q n).2 : ℂ) * Complex.I) -
            TauCeti.CircleSobolev.single n (f.coeff n))‖
        ≤ ∑ n ∈ I, ‖TauCeti.CircleSobolev.single n (((q n).1 : ℂ) + ((q n).2 : ℂ) * Complex.I) -
            TauCeti.CircleSobolev.single n (f.coeff n)‖ := norm_sum_le _ _
      _ < ∑ _n ∈ I, (ε / (2 * (I.card : ℝ))) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
            fun n _ ↦ ?_
          have hsub : TauCeti.CircleSobolev.single (s := s) n
                (((q n).1 : ℂ) + ((q n).2 : ℂ) * Complex.I) -
              TauCeti.CircleSobolev.single (s := s) n (f.coeff n) =
              TauCeti.CircleSobolev.single (s := s) n
                ((((q n).1 : ℂ) + ((q n).2 : ℂ) * Complex.I) - f.coeff n) := by
            apply TauCeti.CircleSobolev.ext; funext m
            simp only [TauCeti.CircleSobolev.coeff_sub, Pi.sub_apply,
              TauCeti.CircleSobolev.coeff_single, Pi.single_apply]
            split_ifs <;> simp
          rw [hsub, TauCeti.CircleSobolev.norm_single]
          have hw_le : TauCeti.CircleSobolev.weight s n ≤
              TauCeti.CircleSobolev.weight s n + 1 := by linarith
          have hw_pos : 0 < TauCeti.CircleSobolev.weight s n + 1 := by
            linarith [TauCeti.CircleSobolev.weight_nonneg s n]
          calc TauCeti.CircleSobolev.weight s n *
                  ‖(((q n).1 : ℂ) + ((q n).2 : ℂ) * Complex.I) - f.coeff n‖
              ≤ (TauCeti.CircleSobolev.weight s n + 1) *
                  ‖(((q n).1 : ℂ) + ((q n).2 : ℂ) * Complex.I) - f.coeff n‖ :=
                mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)
            _ < (TauCeti.CircleSobolev.weight s n + 1) *
                  (ε / (2 * (I.card : ℝ) * (TauCeti.CircleSobolev.weight s n + 1))) :=
                mul_lt_mul_of_pos_left (hq n) hw_pos
            _ = ε / (2 * (I.card : ℝ)) := by field_simp [hw_pos.ne']
      _ = ε / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp [hIcard.ne']
  calc dist (emb l) f ≤ dist (emb l) (dirichletProj s N f) + dist (dirichletProj s N f) f :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff hNf
    _ = ε := add_halves ε

instance RealHSpace.instSecondCountableTopology (s : ℝ) :
    SecondCountableTopology (RealHSpace s) := by
  have : TopologicalSpace.SeparableSpace (HSpace s) := separableSpace_hSpace s
  have h2sob : SecondCountableTopology (HSpace s) := UniformSpace.secondCountable_of_separable _
  exact RealHSpace.toSobₗᵢ (s := s).isometry.isUniformInducing.isInducing.secondCountableTopology

instance RealHSpace.instSeparableSpace (s : ℝ) :
    TopologicalSpace.SeparableSpace (RealHSpace s) := inferInstance

instance instSeparableSpaceRealHSpaceZero (s : ℝ) :
    TopologicalSpace.SeparableSpace (RealHSpaceZero s) := inferInstance

/-- Uniform high-frequency tail decay on a compact time interval $[0, T]$ for any continuous path
$u \in C([0, T]; H^s_0(\mathbb{T}; \mathbb{R}))$. -/
theorem tendsto_sSup_norm_sub_dirichletProjRealZero {s : ℝ} {T : ℝ≥0}
    {u : ℝ≥0 → RealHSpaceZero s} (hu : ContinuousOn u (Iic T)) :
    Tendsto (fun N : ℕ ↦
        sSup ((fun t : ℝ≥0 ↦ ‖u t - dirichletProjRealZero s N (u t)‖) '' Iic T))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcomp : IsCompact (u '' Iic T) :=
    (by rw [← Icc_bot]; exact isCompact_Icc : IsCompact (Iic T)).image_of_continuousOn hu
  obtain ⟨F, hFsub, hFcov⟩ := hcomp.elim_nhds_subcover
    (fun x ↦ Metric.ball x (ε / 4)) (fun x _ ↦ Metric.ball_mem_nhds x (by positivity))
  have hconv : ∀ x ∈ F, ∃ N : ℕ, ‖x - dirichletProjRealZero s N x‖ < ε / 4 := by
    intro x _
    have ht := ((tendsto_const_nhds (x := x)).sub (tendsto_dirichletProjRealZero x)).norm
    rw [sub_self, norm_zero] at ht
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht) (ε / 4) (by positivity)
    exact ⟨N, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl⟩
  choose N₀ hN₀ using hconv
  let Nmax : ℕ := F.attach.sup (fun x ↦ N₀ x.1 x.2)
  refine ⟨Nmax, fun N hN ↦ ?_⟩
  have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖u t - dirichletProjRealZero s N (u t)‖) '' Iic T) :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hle : sSup ((fun t : ℝ≥0 ↦ ‖u t - dirichletProjRealZero s N (u t)‖) '' Iic T) ≤
      3 * (ε / 4) := by
    refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨x, hxF, htx⟩ := Set.mem_iUnion₂.1 (hFcov ⟨t, ht, rfl⟩)
    have hNx : N₀ x hxF ≤ N := (Finset.le_sup (f := fun y : {y // y ∈ F} ↦ N₀ y.1 y.2)
      (Finset.mem_attach F ⟨x, hxF⟩)).trans hN
    have htail_x : ‖x - dirichletProjRealZero s N x‖ ≤ ‖x - dirichletProjRealZero s (N₀ x hxF) x‖ :=
      norm_sub_dirichletProj_anti hNx x.toSob
    have hsplit : u t - dirichletProjRealZero s N (u t) =
        ((u t - x) - dirichletProjRealZero s N (u t - x)) + (x - dirichletProjRealZero s N x) := by
      rw [map_sub]; abel
    have h1 : ‖(u t - x) - dirichletProjRealZero s N (u t - x)‖ ≤ ‖u t - x‖ :=
      norm_sub_dirichletProj_le N (u t - x).toSob
    have h2 : ‖u t - x‖ < ε / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using htx
    calc ‖u t - dirichletProjRealZero s N (u t)‖
        ≤ ‖(u t - x) - dirichletProjRealZero s N (u t - x)‖ +
            ‖x - dirichletProjRealZero s N x‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖u t - x‖ + ‖x - dirichletProjRealZero s (N₀ x hxF) x‖ := add_le_add h1 htail_x
      _ ≤ ε / 4 + ε / 4 := add_le_add h2.le (hN₀ x hxF).le
      _ ≤ 3 * (ε / 4) := by linarith
  linarith

end Papers.arxiv_2610_29935
