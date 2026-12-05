module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_05680.ActionDerivatives
public import Papers.arxiv_2602_05680.FloquetJordan
public import Papers.arxiv_2602_05680.NormalForm
public import Papers.arxiv_2602_05680.PeriodicOrbits
public import Papers.arxiv_2602_05680.PrimaryODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiscale `ε`-Taylor Jet Operators and Differentiation Lemmas (Appendix B)

Formalizes the fast and slow two-scale derivative operators (`twoScaleD0`, `multiscaleSlowDeriv`),
normalized `ε`-Taylor jet coefficients (`taylorJetCoeff`), smoothness of `ε`-parametrized jet
coefficients and `twoScaleDerivOp`, explicit `O(ε⁰)`–`O(ε⁴)` Taylor jets of `multiscaleAnsatz`,
of `(twoScaleDerivOp k₀ ε q)^[2]` and `(twoScaleDerivOp k₀ ε q)^[4]`, and of nonlinear
compositions `ε ↦ V'(h ε)` (used by `NormalFormReduction` to formalize Appendix B of
`arXiv:2602.05680`). All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter Set
open scoped ContDiff Topology

section MultiscaleTaylorJet

/-- Fast two-scale derivative operator `k₀ ∂_Z f(Z, X)`. -/
noncomputable def twoScaleD0 (k₀ : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  k₀ * partialFst f p

theorem twoScaleD0_def (k₀ : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    twoScaleD0 k₀ f p = k₀ * partialFst f p := by rfl

@[simp] theorem twoScaleD0_apply (k₀ : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    twoScaleD0 k₀ f p = k₀ * partialFst f p := by rfl

/-- Slow two-scale derivative operator `q(X) ∂_Z f(Z, X) + ∂_X f(Z, X)`. -/
noncomputable def multiscaleSlowDeriv (q : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  q p.2 * partialFst f p + partialSnd f p

theorem multiscaleSlowDeriv_def (q : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    multiscaleSlowDeriv q f p = q p.2 * partialFst f p + partialSnd f p := by rfl

@[simp] theorem multiscaleSlowDeriv_apply (q : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    multiscaleSlowDeriv q f p = q p.2 * partialFst f p + partialSnd f p := by rfl

/-- Normalized `j`-th Taylor coefficient `(1 / j!) * d^j/dε^j|_{ε=0} f(ε)`. -/
noncomputable def taylorJetCoeff (j : ℕ) (f : ℝ → ℝ) : ℝ :=
  (j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0

theorem taylorJetCoeff_def (j : ℕ) (f : ℝ → ℝ) :
    taylorJetCoeff j f = (j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0 := by rfl

@[simp] theorem taylorJetCoeff_apply (j : ℕ) (f : ℝ → ℝ) :
    taylorJetCoeff j f = (j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0 := by rfl

/-- Zeroth Taylor jet coefficient equals value at `0`. -/
theorem taylorJetCoeff_zero (f : ℝ → ℝ) : taylorJetCoeff 0 f = f 0 := by
  simp [taylorJetCoeff]

private lemma iteratedDeriv_succ_id_mul : ∀ (j : ℕ) {ψ : ℝ → ℝ}, ContDiffAt ℝ (j + 1 : ℕ) ψ 0 →
    iteratedDeriv (j + 1) (fun ε ↦ ε * ψ ε) 0 = (j + 1 : ℝ) * iteratedDeriv j ψ 0
  | 0, ψ, hψ => by
    have hd : HasDerivAt (fun ε ↦ ε * ψ ε) (1 * ψ 0 + 0 * deriv ψ 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).fun_mul (hψ.differentiableAt one_ne_zero).hasDerivAt
    rw [iteratedDeriv_one, hd.deriv]; simp
  | j + 1, ψ, hψ => by
    have hψ1 : ContDiffAt ℝ 1 ψ 0 := hψ.of_le (by exact_mod_cast (by omega : 1 ≤ j + 1 + 1))
    have hnear : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 ψ ε := hψ1.eventually (by simp)
    have hderiv : (fun ε ↦ deriv (fun t ↦ t * ψ t) ε) =ᶠ[𝓝 (0 : ℝ)]
        fun ε ↦ ψ ε + ε * deriv ψ ε := by
      filter_upwards [hnear] with ε hε
      have hd := (hasDerivAt_id ε).fun_mul (hε.differentiableAt one_ne_zero).hasDerivAt
      simpa using hd.deriv
    have hdψ : ContDiffAt ℝ (j + 1 : ℕ) (deriv ψ) 0 := by
      rw [← iteratedDeriv_one]
      exact contDiffAt_iteratedDeriv_of_le (k := 1) (m := j + 1)
        (by simpa [Nat.add_comm] using hψ)
    have hmul : ContDiffAt ℝ (j + 1 : ℕ) (fun ε : ℝ ↦ ε * deriv ψ ε) 0 :=
      contDiffAt_id.mul hdψ
    rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq,
      iteratedDeriv_fun_add (hψ.of_le (by exact_mod_cast Nat.le_succ (j + 1))) hmul,
      iteratedDeriv_succ_id_mul j hdψ, ← iteratedDeriv_succ']
    push_cast; ring

private lemma taylorJetCoeff_id_mul {j : ℕ} {ψ : ℝ → ℝ} (hψ : ContDiffAt ℝ (j + 1 : ℕ) ψ 0) :
    taylorJetCoeff (j + 1) (fun ε ↦ ε * ψ ε) = taylorJetCoeff j ψ := by
  simp only [taylorJetCoeff, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
  rw [iteratedDeriv_succ_id_mul j hψ]
  have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hj]

private lemma taylorJetCoeff_zero_id_mul (ψ : ℝ → ℝ) :
    taylorJetCoeff 0 (fun ε ↦ ε * ψ ε) = 0 := by
  simp

/-- Linearity of `taylorJetCoeff` under pointwise addition of `C^j` functions. -/
theorem taylorJetCoeff_add {j : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ j f 0) (hg : ContDiffAt ℝ j g 0) :
    taylorJetCoeff j (fun ε ↦ f ε + g ε) = taylorJetCoeff j f + taylorJetCoeff j g := by
  simp only [taylorJetCoeff, iteratedDeriv_fun_add hf hg, mul_add]

/-- Homogeneity of `taylorJetCoeff` under constant scalar multiplication. -/
theorem taylorJetCoeff_const_mul (j : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    taylorJetCoeff j (fun ε ↦ c * f ε) = c * taylorJetCoeff j f := by
  simp only [taylorJetCoeff, iteratedDeriv_const_mul_field]; ring

private lemma partialFst_iterate_partialSnd_eq {I U : Set ℝ} (hI : IsOpen I) (hU : IsOpen U)
    {Ψ : ℝ × ℝ → ℝ} :
    ∀ j : ℕ, ContDiffOn ℝ (j + 1 : ℕ) Ψ (I ×ˢ U) → ∀ {ε s : ℝ}, ε ∈ I → s ∈ U →
      partialFst^[j] (partialSnd Ψ) (ε, s) = partialSnd (partialFst^[j] Ψ) (ε, s)
  | 0, _, _, _, _, _ => by simp
  | j + 1, hΨ, ε, s, hε, hs => by
    have hΩ : IsOpen (I ×ˢ U) := hI.prod hU
    have hcongr : EqOn (partialFst^[j] (partialSnd Ψ)) (partialSnd (partialFst^[j] Ψ)) (I ×ˢ U) :=
      fun p hp ↦ partialFst_iterate_partialSnd_eq hI hU j
        (hΨ.of_le (by exact_mod_cast (by omega : j + 1 ≤ j + 1 + 1))) hp.1 hp.2
    have hFstj : ContDiffOn ℝ 2 (partialFst^[j] Ψ) (I ×ˢ U) :=
      contDiffOn_partialFst_iterate (n := 2) (m := 2 + j) j hΩ
        (hΨ.of_le (by exact_mod_cast (by omega : 2 + j ≤ j + 1 + 1))) le_rfl
    rw [Function.iterate_succ_apply' (f := partialFst), partialFst_congrOn hΩ ⟨hε, hs⟩ hcongr,
      partialFst_partialSnd_eq_partialSnd_partialFst hΩ hFstj ⟨hε, hs⟩,
      show partialFst (partialFst^[j] Ψ) = partialFst^[j + 1] Ψ from
        (Function.iterate_succ_apply' partialFst j Ψ).symm]

private lemma iteratedDeriv_partialFst_comm {Iε : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {H : ℝ → ℝ × ℝ → ℝ} {j : ℕ}
    (hH : ContDiffOn ℝ (j + 1 : ℕ) (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J))
    {p : ℝ × ℝ} (hp : p ∈ J) :
    iteratedDeriv j (fun ε ↦ partialFst (H ε) p) 0 =
      partialFst (fun q ↦ iteratedDeriv j (fun ε ↦ H ε q) 0) p := by
  let U : Set ℝ := {z | (z, p.2) ∈ J}
  have hU : IsOpen U := (continuous_id.prodMk continuous_const).isOpen_preimage J hJ
  have hpU : p.1 ∈ U := by simpa [U] using hp
  let Ψ : ℝ × ℝ → ℝ := fun b ↦ H b.1 (b.2, p.2)
  have hΨ : ContDiffOn ℝ (j + 1 : ℕ) Ψ (Iε ×ˢ U) := by
    refine hH.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const)) ?_
    rintro ⟨ε, z⟩ ⟨hε, hz⟩; exact ⟨hε, hz⟩
  have h1 : (fun ε ↦ partialFst (H ε) p) = fun ε ↦ partialSnd Ψ (ε, p.1) := funext fun ε ↦ rfl
  have h2 : (fun z ↦ iteratedDeriv j (fun ε ↦ H ε (z, p.2)) 0) =
      fun z ↦ partialFst^[j] Ψ (0, z) := funext fun z ↦
    (partialFst_iterate_uncurry (fun ε z' ↦ Ψ (ε, z')) j 0 z).symm
  have h3 : iteratedDeriv j (fun ε ↦ partialSnd Ψ (ε, p.1)) 0 =
      partialFst^[j] (partialSnd Ψ) (0, p.1) :=
    (partialFst_iterate_uncurry (fun ε z ↦ partialSnd Ψ (ε, z)) j 0 p.1).symm
  rw [h1, h3, partialFst_iterate_partialSnd_eq hIε hU j hΨ h0 hpU, partialFst_def, partialSnd_def]
  change deriv (fun z ↦ partialFst^[j] Ψ (0, z)) p.1 =
    deriv (fun z ↦ iteratedDeriv j (fun ε ↦ H ε (z, p.2)) 0) p.1
  rw [h2]

private lemma iteratedDeriv_partialSnd_comm {Iε : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {H : ℝ → ℝ × ℝ → ℝ} {j : ℕ}
    (hH : ContDiffOn ℝ (j + 1 : ℕ) (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J))
    {p : ℝ × ℝ} (hp : p ∈ J) :
    iteratedDeriv j (fun ε ↦ partialSnd (H ε) p) 0 =
      partialSnd (fun q ↦ iteratedDeriv j (fun ε ↦ H ε q) 0) p := by
  let U : Set ℝ := {x | (p.1, x) ∈ J}
  have hU : IsOpen U := (continuous_const.prodMk continuous_id).isOpen_preimage J hJ
  have hpU : p.2 ∈ U := by simpa [U] using hp
  let Ψ : ℝ × ℝ → ℝ := fun b ↦ H b.1 (p.1, b.2)
  have hΨ : ContDiffOn ℝ (j + 1 : ℕ) Ψ (Iε ×ˢ U) := by
    refine hH.comp (contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd)) ?_
    rintro ⟨ε, x⟩ ⟨hε, hx⟩; exact ⟨hε, hx⟩
  have h1 : (fun ε ↦ partialSnd (H ε) p) = fun ε ↦ partialSnd Ψ (ε, p.2) := funext fun ε ↦ rfl
  have h2 : (fun x ↦ iteratedDeriv j (fun ε ↦ H ε (p.1, x)) 0) =
      fun x ↦ partialFst^[j] Ψ (0, x) := funext fun x ↦
    (partialFst_iterate_uncurry (fun ε x' ↦ Ψ (ε, x')) j 0 x).symm
  have h3 : iteratedDeriv j (fun ε ↦ partialSnd Ψ (ε, p.2)) 0 =
      partialFst^[j] (partialSnd Ψ) (0, p.2) :=
    (partialFst_iterate_uncurry (fun ε x ↦ partialSnd Ψ (ε, x)) j 0 p.2).symm
  rw [h1, h3, partialFst_iterate_partialSnd_eq hIε hU j hΨ h0 hpU, partialSnd_def, partialSnd_def]
  change deriv (fun x ↦ partialFst^[j] Ψ (0, x)) p.2 =
    deriv (fun x ↦ iteratedDeriv j (fun ε ↦ H ε (p.1, x)) 0) p.2
  rw [h2]

private lemma contDiffOn_fderiv_dir_param {Iε : Set ℝ} (hIε : IsOpen Iε) {J : Set (ℝ × ℝ)}
    (hJ : IsOpen J) {H : ℝ → ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J)) (v : ℝ × ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun b : ℝ × ℝ × ℝ ↦ H b.1 b.2) a v)
      (Iε ×ˢ J) := by
  have hΩ : IsOpen (Iε ×ˢ J) := hIε.prod hJ
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2)) (Iε ×ˢ J) := by
    refine contDiffOn_infty.2 fun n ↦ ?_
    exact (hH.of_le (by simp) :
      ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) _).fderiv_of_isOpen
      hΩ le_rfl
  exact hfderiv.clm_apply (contDiffOn_const (c := v))

private lemma contDiffOn_partialFst_param {Iε : Set ℝ} (hIε : IsOpen Iε) {J : Set (ℝ × ℝ)}
    (hJ : IsOpen J) {H : ℝ → ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ partialFst (H a.1) a.2) (Iε ×ˢ J) := by
  have hΩ : IsOpen (Iε ×ˢ J) := hIε.prod hJ
  refine (contDiffOn_fderiv_dir_param hIε hJ hH ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))).congr
    fun ⟨ε, p⟩ hp ↦ ?_
  have hd := ((hH.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hcurve : HasDerivAt (fun z : ℝ ↦ (ε, (z, p.2))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) p.1 :=
    (hasDerivAt_const p.1 ε).prodMk ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact (hd.comp_hasDerivAt p.1 hcurve).deriv

private lemma contDiffOn_partialSnd_param {Iε : Set ℝ} (hIε : IsOpen Iε) {J : Set (ℝ × ℝ)}
    (hJ : IsOpen J) {H : ℝ → ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ partialSnd (H a.1) a.2) (Iε ×ˢ J) := by
  have hΩ : IsOpen (Iε ×ˢ J) := hIε.prod hJ
  refine (contDiffOn_fderiv_dir_param hIε hJ hH ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))).congr
    fun ⟨ε, p⟩ hp ↦ ?_
  have hd := ((hH.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hcurve : HasDerivAt (fun x : ℝ ↦ (ε, (p.1, x))) ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) p.2 :=
    (hasDerivAt_const p.2 ε).prodMk ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  exact (hd.comp_hasDerivAt p.2 hcurve).deriv

/-- Smoothness of `(ε, p) ↦ twoScaleDerivOp k₀ ε q (H ε) p` on `Iε ×ˢ J`. -/
theorem contDiffOn_twoScaleDerivOp_param {Iε : Set ℝ} (hIε : IsOpen Iε)
    {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {k₀ : ℝ} {q : ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Prod.snd '' J)) {H : ℝ → ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ twoScaleDerivOp k₀ a.1 q (H a.1) a.2) (Iε ×ˢ J) := by
  have hc1 := contDiffOn_partialFst_param hIε hJ hH
  have hc2 := contDiffOn_partialSnd_param hIε hJ hH
  have hq' : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ q a.2.2) (Iε ×ˢ J) :=
    hq.comp ((contDiffOn_snd : ContDiffOn ℝ ∞ Prod.snd J).comp contDiffOn_snd
      fun _ ha ↦ ha.2) fun _ ha ↦ Set.mem_image_of_mem _ ha.2
  have hcoeff : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ k₀ + a.1 * q a.2.2) (Iε ×ˢ J) :=
    contDiffOn_const.add (contDiffOn_fst.mul hq')
  exact ((hcoeff.mul hc1).add (contDiffOn_fst.mul hc2)).congr fun a _ ↦
    twoScaleDerivOp_apply k₀ a.1 q (H a.1) a.2

private lemma taylorJetCoeff_twoScaleDerivOp_zero {k₀ : ℝ} {q : ℝ → ℝ}
    {H : ℝ → ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    taylorJetCoeff 0 (fun ε ↦ twoScaleDerivOp k₀ ε q (H ε) p) =
      twoScaleD0 k₀ (fun q' ↦ taylorJetCoeff 0 (fun ε ↦ H ε q')) p := by
  simp [twoScaleD0]

private lemma taylorJetCoeff_twoScaleDerivOp_succ {Iε : Set ℝ} (hIε : IsOpen Iε)
    (h0 : (0 : ℝ) ∈ Iε) {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {k₀ : ℝ} {q : ℝ → ℝ}
    {H : ℝ → ℝ × ℝ → ℝ} {j : ℕ}
    (hH : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J))
    {p : ℝ × ℝ} (hp : p ∈ J) :
    taylorJetCoeff (j + 1) (fun ε ↦ twoScaleDerivOp k₀ ε q (H ε) p) =
      twoScaleD0 k₀ (fun q' ↦ taylorJetCoeff (j + 1) (fun ε ↦ H ε q')) p +
        multiscaleSlowDeriv q (fun q' ↦ taylorJetCoeff j (fun ε ↦ H ε q')) p := by
  have hH_slice : ∀ (r : ℕ) (f : ℝ → ℝ × ℝ → ℝ),
      ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ f a.1 a.2) (Iε ×ˢ J) →
      ContDiffAt ℝ r (fun ε ↦ f ε p) 0 := fun r f hf ↦ by
    have hc : ContDiffOn ℝ ∞ (fun ε ↦ f ε p) Iε :=
      hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun ε hε ↦ ⟨hε, hp⟩
    exact (hc.contDiffAt (hIε.mem_nhds h0)).of_le (by simp)
  have hpf1 := contDiffOn_partialFst_param hIε hJ hH
  have hpf2 := contDiffOn_partialSnd_param hIε hJ hH
  have hcF1 : ContDiffAt ℝ (j + 1 : ℕ) (fun ε ↦ partialFst (H ε) p) 0 := hH_slice _ _ hpf1
  have hcF2 : ContDiffAt ℝ (j + 1 : ℕ) (fun ε ↦ partialSnd (H ε) p) 0 := hH_slice _ _ hpf2
  have hcD1 : ContDiffAt ℝ (j + 1 : ℕ) (fun ε ↦ multiscaleSlowDeriv q (H ε) p) 0 :=
    (contDiffAt_const.mul hcF1).add hcF2
  have hsplit : (fun ε ↦ twoScaleDerivOp k₀ ε q (H ε) p) =
      fun ε ↦ k₀ * partialFst (H ε) p + ε * multiscaleSlowDeriv q (H ε) p := funext fun ε ↦ by
    simp only [twoScaleDerivOp_apply, multiscaleSlowDeriv]; ring
  have hc_mul : ContDiffAt ℝ (j + 1 : ℕ)
      (fun ε : ℝ ↦ ε * multiscaleSlowDeriv q (H ε) p) 0 :=
    contDiffAt_id.mul hcD1
  rw [hsplit, taylorJetCoeff_add (contDiffAt_const.mul hcF1) hc_mul,
    taylorJetCoeff_const_mul, taylorJetCoeff_id_mul hcD1]
  have hH_n : ContDiffOn ℝ (j + 2 : ℕ) (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J) :=
    hH.of_le (by simp)
  have hH_n1 : ContDiffOn ℝ (j + 1 : ℕ) (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J) :=
    hH.of_le (by simp)
  have hC1 : taylorJetCoeff (j + 1) (fun ε ↦ partialFst (H ε) p) =
      partialFst (fun q' ↦ taylorJetCoeff (j + 1) (fun ε ↦ H ε q')) p := by
    simp only [taylorJetCoeff]
    rw [iteratedDeriv_partialFst_comm hIε h0 hJ hH_n hp, partialFst_def]
    change _ = deriv (fun z ↦ (((j + 1).factorial : ℝ)⁻¹ * iteratedDeriv (j + 1)
      (fun ε ↦ H ε (z, p.2)) 0)) p.1
    rw [deriv_const_mul_field]
  have hC2 : taylorJetCoeff j (fun ε ↦ partialFst (H ε) p) =
      partialFst (fun q' ↦ taylorJetCoeff j (fun ε ↦ H ε q')) p := by
    simp only [taylorJetCoeff]
    rw [iteratedDeriv_partialFst_comm hIε h0 hJ hH_n1 hp, partialFst_def]
    change _ = deriv (fun z ↦ ((j.factorial : ℝ)⁻¹ * iteratedDeriv j
      (fun ε ↦ H ε (z, p.2)) 0)) p.1
    rw [deriv_const_mul_field]
  have hC3 : taylorJetCoeff j (fun ε ↦ partialSnd (H ε) p) =
      partialSnd (fun q' ↦ taylorJetCoeff j (fun ε ↦ H ε q')) p := by
    simp only [taylorJetCoeff]
    rw [iteratedDeriv_partialSnd_comm hIε h0 hJ hH_n1 hp, partialSnd_def]
    change _ = deriv (fun x ↦ ((j.factorial : ℝ)⁻¹ * iteratedDeriv j
      (fun ε ↦ H ε (p.1, x)) 0)) p.2
    rw [deriv_const_mul_field]
  rw [hC1]
  have hcF1_j : ContDiffAt ℝ j (fun ε ↦ partialFst (H ε) p) 0 :=
    hcF1.of_le (by exact_mod_cast Nat.le_succ j)
  have hcF2_j : ContDiffAt ℝ j (fun ε ↦ partialSnd (H ε) p) 0 :=
    hcF2.of_le (by exact_mod_cast Nat.le_succ j)
  have hD1eq : taylorJetCoeff j (fun ε ↦ multiscaleSlowDeriv q (H ε) p) =
      multiscaleSlowDeriv q (fun q' ↦ taylorJetCoeff j (fun ε ↦ H ε q')) p := by
    simp only [multiscaleSlowDeriv]
    rw [taylorJetCoeff_add (contDiffAt_const.mul hcF1_j) hcF2_j, taylorJetCoeff_const_mul,
      hC2, hC3]
  rw [hD1eq]; simp only [twoScaleD0, multiscaleSlowDeriv]

private noncomputable def paramDeriv (H : ℝ → ℝ × ℝ → ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun ε p ↦ deriv (fun t ↦ H t p) ε

private lemma contDiffOn_paramDeriv {Iε : Set ℝ} (hIε : IsOpen Iε) {J : Set (ℝ × ℝ)}
    (hJ : IsOpen J) {H : ℝ → ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J)) :
    ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ paramDeriv H a.1 a.2) (Iε ×ˢ J) := by
  have hΩ : IsOpen (Iε ×ˢ J) := hIε.prod hJ
  refine (contDiffOn_fderiv_dir_param hIε hJ hH ((1 : ℝ), (0 : ℝ × ℝ))).congr
    fun ⟨ε, p⟩ hp ↦ ?_
  have hd := ((hH.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hcurve : HasDerivAt (fun t : ℝ ↦ (t, p)) ((1 : ℝ), (0 : ℝ × ℝ)) ε :=
    (hasDerivAt_id ε).prodMk (hasDerivAt_const ε p)
  exact (hd.comp_hasDerivAt ε hcurve).deriv

private lemma iteratedDeriv_eq_paramDeriv_iterate (H : ℝ → ℝ × ℝ → ℝ) :
    ∀ (j : ℕ) (ε : ℝ) (p : ℝ × ℝ),
      iteratedDeriv j (fun t ↦ H t p) ε = paramDeriv^[j] H ε p
  | 0, _, _ => rfl
  | j + 1, ε, p => by
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : (iteratedDeriv j fun t ↦ H t p) = fun t ↦ paramDeriv^[j] H t p :=
      funext fun t ↦ iteratedDeriv_eq_paramDeriv_iterate H j t p
    rw [hfun]; rfl

/-- Smoothness of the `j`-th `ε`-Taylor jet coefficient `p ↦ taylorJetCoeff j (H · p)` on `J`. -/
theorem contDiffOn_taylorJetCoeff {Iε : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {H : ℝ → ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J)) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun p ↦ taylorJetCoeff j (fun ε ↦ H ε p)) J := by
  have hiter : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ paramDeriv^[j] H a.1 a.2) (Iε ×ˢ J) := by
    induction j with
    | zero => simpa using hH
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact contDiffOn_paramDeriv hIε hJ ih
  have hslice : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ paramDeriv^[j] H 0 p) J :=
    hiter.comp (contDiffOn_const.prodMk contDiffOn_id) fun p hp ↦ ⟨h0, hp⟩
  have hEq : (fun p ↦ taylorJetCoeff j (fun ε ↦ H ε p)) =
      fun p ↦ (j.factorial : ℝ)⁻¹ * paramDeriv^[j] H 0 p := funext fun p ↦ by
    rw [taylorJetCoeff, iteratedDeriv_eq_paramDeriv_iterate]
  rw [hEq]
  exact contDiffOn_const.mul hslice

/-- Explicit Taylor jet coefficients (`j = 0, 1, 2, 3, 4`) of `multiscaleAnsatz` at `ε = 0`. -/
theorem taylorJetCoeff_ansatz {Iε : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    {I : Set ℝ} (hI : IsOpen I) {k₀ : ℝ} {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    {q : ℝ → ℝ} {w₂ w₃ w₄ : ℝ → ℝ → ℝ} {Z X : ℝ}
    (hmap : ∀ ε ∈ Iε, k₀ + ε * q X ∈ I) :
    taylorJetCoeff 0 (fun ε ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε Z X) = û k₀ Z ∧
    taylorJetCoeff 1 (fun ε ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε Z X) =
      q X * familyMixedDeriv û 1 0 k₀ Z ∧
    taylorJetCoeff 2 (fun ε ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε Z X) =
      (1 / 2 : ℝ) * q X ^ 2 * familyMixedDeriv û 2 0 k₀ Z + w₂ Z X ∧
    taylorJetCoeff 3 (fun ε ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε Z X) =
      (1 / 6 : ℝ) * q X ^ 3 * familyMixedDeriv û 3 0 k₀ Z + w₃ Z X ∧
    taylorJetCoeff 4 (fun ε ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε Z X) =
      (1 / 24 : ℝ) * q X ^ 4 * familyMixedDeriv û 4 0 k₀ Z + w₄ Z X := by
  have hpoly : ContDiff ℝ ∞ (fun ε : ℝ ↦ ε ^ 2 * (w₂ Z X + ε * w₃ Z X + ε ^ 2 * w₄ Z X)) :=
    (contDiff_id.pow 2).mul
      ((contDiff_const.add (contDiff_id.mul contDiff_const)).add
        ((contDiff_id.pow 2).mul contDiff_const))
  have hû_eps : ContDiffOn ℝ ∞ (fun ε : ℝ ↦ û (k₀ + ε * q X) Z) Iε := by
    refine hu.comp ((contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)).prodMk
      contDiffOn_const) fun ε hε ↦ ⟨hmap ε hε, Set.mem_univ Z⟩
  have hû_at : ∀ n : ℕ, ContDiffAt ℝ n (fun ε : ℝ ↦ û (k₀ + ε * q X) Z) 0 := fun n ↦
    (hû_eps.contDiffAt (hIε.mem_nhds h0)).of_le (by simp)
  have hpoly_at : ∀ n : ℕ, ContDiffAt ℝ n
      (fun ε : ℝ ↦ ε ^ 2 * (w₂ Z X + ε * w₃ Z X + ε ^ 2 * w₄ Z X)) 0 := fun n ↦
    hpoly.contDiffAt.of_le (by simp)
  have haff : ∀ j : ℕ, iteratedDeriv j (fun ε ↦ û (k₀ + ε * q X) Z) 0 =
      q X ^ j * familyMixedDeriv û j 0 k₀ Z := fun j ↦ by
    have hline : ContDiffAt ℝ j (fun k' ↦ û k' Z) (q X * 0 + k₀) := by
      have hcd : ContDiffOn ℝ ∞ (fun k' ↦ û k' Z) I :=
        hu.comp (contDiffOn_id.prodMk contDiffOn_const) fun k' hk' ↦ ⟨hk', Set.mem_univ Z⟩
      have hk0 : k₀ ∈ I := by simpa using hmap 0 h0
      rw [mul_zero, zero_add]
      exact (hcd.contDiffAt (hI.mem_nhds hk0)).of_le (by simp)
    have hid := iteratedDeriv_comp_affine_at (q X) k₀ j hline
    have hfun : (fun y ↦ û (q X * y + k₀) Z) = fun ε ↦ û (k₀ + ε * q X) Z :=
      funext fun ε ↦ by ring_nf
    rw [hfun] at hid
    simpa [smul_eq_mul, mul_zero, zero_add, familyMixedDeriv_def, partialFst_iterate_uncurry]
      using hid
  let p4 : ℝ → ℝ := fun _ ↦ w₄ Z X
  let p3 : ℝ → ℝ := fun ε ↦ w₃ Z X + ε * p4 ε
  let p2 : ℝ → ℝ := fun ε ↦ w₂ Z X + ε * p3 ε
  let p1 : ℝ → ℝ := fun ε ↦ ε * p2 ε
  have hc4 : ContDiff ℝ ∞ p4 := contDiff_const
  have hc3 : ContDiff ℝ ∞ p3 :=
    contDiff_const.add ((contDiff_id : ContDiff ℝ ∞ (fun ε : ℝ ↦ ε)).mul hc4)
  have hc2 : ContDiff ℝ ∞ p2 :=
    contDiff_const.add ((contDiff_id : ContDiff ℝ ∞ (fun ε : ℝ ↦ ε)).mul hc3)
  have hc1 : ContDiff ℝ ∞ p1 :=
    (contDiff_id : ContDiff ℝ ∞ (fun ε : ℝ ↦ ε)).mul hc2
  have hpolyeq : (fun ε : ℝ ↦ ε ^ 2 * (w₂ Z X + ε * w₃ Z X + ε ^ 2 * w₄ Z X)) =
      fun ε ↦ ε * p1 ε := funext fun ε ↦ by dsimp [p1, p2, p3, p4]; ring
  have hp0 : taylorJetCoeff 0 (fun ε ↦ ε ^ 2 * (w₂ Z X + ε * w₃ Z X + ε ^ 2 * w₄ Z X)) = 0 := by
    simp
  have hp1 : taylorJetCoeff 1 (fun ε ↦ ε ^ 2 * (w₂ Z X + ε * w₃ Z X + ε ^ 2 * w₄ Z X)) = 0 := by
    rw [hpolyeq, taylorJetCoeff_id_mul (hc1.contDiffAt.of_le (by simp))]
    exact taylorJetCoeff_zero_id_mul _
  have hp2 : taylorJetCoeff 2 (fun ε ↦ ε ^ 2 * (w₂ Z X + ε * w₃ Z X + ε ^ 2 * w₄ Z X)) =
      w₂ Z X := by
    rw [hpolyeq, taylorJetCoeff_id_mul (hc1.contDiffAt.of_le (by simp)),
      taylorJetCoeff_id_mul (hc2.contDiffAt.of_le (by simp))]
    simp [p2]
  have hp3 : taylorJetCoeff 3 (fun ε ↦ ε ^ 2 * (w₂ Z X + ε * w₃ Z X + ε ^ 2 * w₄ Z X)) =
      w₃ Z X := by
    rw [hpolyeq, taylorJetCoeff_id_mul (hc1.contDiffAt.of_le (by simp)),
      taylorJetCoeff_id_mul (hc2.contDiffAt.of_le (by simp))]
    change taylorJetCoeff 1 (fun ε ↦ w₂ Z X + ε * p3 ε) = w₃ Z X
    have hm3 : ContDiffAt ℝ 1 (fun ε : ℝ ↦ ε * p3 ε) 0 :=
      contDiffAt_id.mul (hc3.contDiffAt.of_le (by simp))
    rw [taylorJetCoeff_add contDiffAt_const hm3,
      show taylorJetCoeff 1 (fun _ : ℝ ↦ w₂ Z X) = 0 by
        simp [taylorJetCoeff, iteratedDeriv_one, deriv_const'],
      show (1 : ℕ) = 0 + 1 from rfl, taylorJetCoeff_id_mul (hc3.contDiffAt.of_le (by simp))]
    simp [p3]
  have hp4 : taylorJetCoeff 4 (fun ε ↦ ε ^ 2 * (w₂ Z X + ε * w₃ Z X + ε ^ 2 * w₄ Z X)) =
      w₄ Z X := by
    rw [hpolyeq, taylorJetCoeff_id_mul (hc1.contDiffAt.of_le (by simp)),
      taylorJetCoeff_id_mul (hc2.contDiffAt.of_le (by simp))]
    change taylorJetCoeff 2 (fun ε ↦ w₂ Z X + ε * p3 ε) = w₄ Z X
    have hm3 : ContDiffAt ℝ 2 (fun ε : ℝ ↦ ε * p3 ε) 0 :=
      contDiffAt_id.mul (hc3.contDiffAt.of_le (by simp))
    have hm4 : ContDiffAt ℝ 1 (fun ε : ℝ ↦ ε * p4 ε) 0 :=
      contDiffAt_id.mul (hc4.contDiffAt.of_le (by simp))
    rw [taylorJetCoeff_add contDiffAt_const hm3,
      show taylorJetCoeff 2 (fun _ : ℝ ↦ w₂ Z X) = 0 by
        simp [taylorJetCoeff, iteratedDeriv_succ, deriv_const'],
      taylorJetCoeff_id_mul (hc3.contDiffAt.of_le (by simp))]
    change 0 + taylorJetCoeff 1 (fun ε ↦ w₃ Z X + ε * p4 ε) = w₄ Z X
    rw [taylorJetCoeff_add contDiffAt_const hm4,
      show taylorJetCoeff 1 (fun _ : ℝ ↦ w₃ Z X) = 0 by
        simp [taylorJetCoeff, iteratedDeriv_one, deriv_const'],
      show (1 : ℕ) = 0 + 1 from rfl, taylorJetCoeff_id_mul (hc4.contDiffAt.of_le (by simp))]
    simp [p4]
  have heq : (fun ε ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε Z X) = fun ε ↦
      û (k₀ + ε * q X) Z + ε ^ 2 * (w₂ Z X + ε * w₃ Z X + ε ^ 2 * w₄ Z X) :=
    funext fun ε ↦ multiscaleAnsatz_apply k₀ û q w₂ w₃ w₄ ε Z X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq, taylorJetCoeff_add (hû_at 0) (hpoly_at 0), hp0, add_zero, taylorJetCoeff_zero,
      zero_mul, add_zero]
  · rw [heq, taylorJetCoeff_add (hû_at 1) (hpoly_at 1), hp1, add_zero, taylorJetCoeff,
      haff 1]; norm_num
  · rw [heq, taylorJetCoeff_add (hû_at 2) (hpoly_at 2), hp2, taylorJetCoeff, haff 2]
    norm_num; ring
  · rw [heq, taylorJetCoeff_add (hû_at 3) (hpoly_at 3), hp3, taylorJetCoeff, haff 3]
    norm_num; ring
  · rw [heq, taylorJetCoeff_add (hû_at 4) (hpoly_at 4), hp4, taylorJetCoeff, haff 4]
    norm_num; ring

/-- Additivity of `twoScaleD0` on open planar domains. -/
theorem twoScaleD0_add {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {k₀ : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f J) (hg : ContDiffOn ℝ 1 g J) {p : ℝ × ℝ} (hp : p ∈ J) :
    twoScaleD0 k₀ (fun q ↦ f q + g q) p = twoScaleD0 k₀ f p + twoScaleD0 k₀ g p := by
  simp only [twoScaleD0, partialFst_def]
  change k₀ * deriv (fun z ↦ f (z, p.2) + g (z, p.2)) p.1 = _
  rw [deriv_fun_add (contDiffOn_differentiableAt_fst hf hJ le_rfl hp)
    (contDiffOn_differentiableAt_fst hg hJ le_rfl hp)]
  ring

/-- Homogeneity of `twoScaleD0` under constant scalar multiplication. -/
theorem twoScaleD0_const_mul (k₀ c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    twoScaleD0 k₀ (fun q ↦ c * f q) p = c * twoScaleD0 k₀ f p := by
  simp only [twoScaleD0, partialFst_def]
  change k₀ * deriv (fun z ↦ c * f (z, p.2)) p.1 = c * (k₀ * deriv (fun z ↦ f (z, p.2)) p.1)
  rw [deriv_const_mul_field]; ring

/-- Congruence of `twoScaleD0` for functions agreeing on an open set `J`. -/
theorem twoScaleD0_congrOn {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {k₀ : ℝ} {f g : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hp : p ∈ J) (hfg : EqOn f g J) :
    twoScaleD0 k₀ f p = twoScaleD0 k₀ g p := by
  simp only [twoScaleD0, partialFst_congrOn hJ hp hfg]

/-- Additivity of `multiscaleSlowDeriv` on open planar domains. -/
theorem multiscaleSlowDeriv_add {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {q : ℝ → ℝ}
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f J) (hg : ContDiffOn ℝ 1 g J)
    {p : ℝ × ℝ} (hp : p ∈ J) :
    multiscaleSlowDeriv q (fun r ↦ f r + g r) p =
      multiscaleSlowDeriv q f p + multiscaleSlowDeriv q g p := by
  simp only [multiscaleSlowDeriv, partialFst_def, partialSnd_def]
  change q p.2 * deriv (fun z ↦ f (z, p.2) + g (z, p.2)) p.1 +
      deriv (fun x ↦ f (p.1, x) + g (p.1, x)) p.2 = _
  rw [deriv_fun_add (contDiffOn_differentiableAt_fst hf hJ le_rfl hp)
      (contDiffOn_differentiableAt_fst hg hJ le_rfl hp),
    deriv_fun_add (contDiffOn_differentiableAt_snd hf hJ le_rfl hp)
      (contDiffOn_differentiableAt_snd hg hJ le_rfl hp)]
  ring

/-- Homogeneity of `multiscaleSlowDeriv` under constant scalar multiplication. -/
theorem multiscaleSlowDeriv_const_mul (q : ℝ → ℝ) (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    multiscaleSlowDeriv q (fun r ↦ c * f r) p = c * multiscaleSlowDeriv q f p := by
  simp only [multiscaleSlowDeriv, partialFst_def, partialSnd_def]
  change q p.2 * deriv (fun z ↦ c * f (z, p.2)) p.1 + deriv (fun x ↦ c * f (p.1, x)) p.2 = _
  rw [deriv_const_mul_field, deriv_const_mul_field]; ring

/-- Congruence of `multiscaleSlowDeriv` for functions agreeing on an open set `J`. -/
theorem multiscaleSlowDeriv_congrOn {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {q : ℝ → ℝ}
    {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ J) (hfg : EqOn f g J) :
    multiscaleSlowDeriv q f p = multiscaleSlowDeriv q g p := by
  simp only [multiscaleSlowDeriv, partialFst_congrOn hJ hp hfg, partialSnd_congrOn hJ hp hfg]

/-- Smoothness of `twoScaleD0 k₀ f` on an open planar domain `J`. -/
theorem contDiffOn_twoScaleD0 {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {k₀ : ℝ} {n m : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f J) (hnm : n + 1 ≤ m) :
    ContDiffOn ℝ n (twoScaleD0 k₀ f) J :=
  contDiffOn_const.mul (contDiffOn_partialFst (hf.of_le (by exact_mod_cast hnm)) hJ)

/-- Smoothness of `multiscaleSlowDeriv q f` on an open planar domain `J`. -/
theorem contDiffOn_multiscaleSlowDeriv {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {q : ℝ → ℝ} {n m : ℕ}
    (hq : ContDiffOn ℝ n q (Prod.snd '' J)) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f J)
    (hnm : n + 1 ≤ m) :
    ContDiffOn ℝ n (multiscaleSlowDeriv q f) J :=
  ((hq.comp contDiffOn_snd fun _ hp ↦ Set.mem_image_of_mem _ hp).mul
    (contDiffOn_partialFst (hf.of_le (by exact_mod_cast hnm)) hJ)).add
    (contDiffOn_partialSnd (hf.of_le (by exact_mod_cast hnm)) hJ)

private lemma twoScaleD0_multiscaleSlowDeriv_comm {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {k₀ : ℝ}
    {q : ℝ → ℝ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f J) {p : ℝ × ℝ} (hp : p ∈ J) :
    twoScaleD0 k₀ (multiscaleSlowDeriv q f) p = multiscaleSlowDeriv q (twoScaleD0 k₀ f) p := by
  have hfst : DifferentiableAt ℝ (fun z ↦ q p.2 * partialFst f (z, p.2)) p.1 :=
    (contDiffOn_differentiableAt_fst (contDiffOn_partialFst hf hJ) hJ le_rfl hp).const_mul _
  have hsnd : DifferentiableAt ℝ (fun z ↦ partialSnd f (z, p.2)) p.1 :=
    contDiffOn_differentiableAt_fst (contDiffOn_partialSnd hf hJ) hJ le_rfl hp
  have h1 : partialFst (multiscaleSlowDeriv q f) p =
      q p.2 * partialFst (partialFst f) p + partialFst (partialSnd f) p := by
    rw [partialFst_def]
    change deriv (fun z ↦ q p.2 * partialFst f (z, p.2) + partialSnd f (z, p.2)) p.1 = _
    rw [deriv_fun_add hfst hsnd, deriv_const_mul_field]; rfl
  have h2 : partialFst (twoScaleD0 k₀ f) p = k₀ * partialFst (partialFst f) p := by
    rw [partialFst_def]
    change deriv (fun z ↦ k₀ * partialFst f (z, p.2)) p.1 = _
    rw [deriv_const_mul_field]; rfl
  have h3 : partialSnd (twoScaleD0 k₀ f) p = k₀ * partialSnd (partialFst f) p := by
    rw [partialSnd_def]
    change deriv (fun x ↦ k₀ * partialFst f (p.1, x)) p.2 = _
    rw [deriv_const_mul_field]; rfl
  simp only [twoScaleD0, multiscaleSlowDeriv]
  rw [h1, h2, h3, partialFst_partialSnd_eq_partialSnd_partialFst hJ hf hp]; ring

/-- Congruence of `(twoScaleD0 k₀)^[m]` for functions agreeing on an open set `J`. -/
theorem twoScaleD0_iterate_congrOn {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {k₀ : ℝ} :
    ∀ (m : ℕ) {f g : ℝ × ℝ → ℝ}, EqOn f g J →
      ∀ {p : ℝ × ℝ}, p ∈ J → (twoScaleD0 k₀)^[m] f p = (twoScaleD0 k₀)^[m] g p
  | 0, _, _, hfg, _, hp => hfg hp
  | m + 1, f, g, hfg, p, hp => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact twoScaleD0_congrOn hJ hp fun q hq ↦ twoScaleD0_iterate_congrOn hJ m hfg hq

/-- Congruence of `(multiscaleSlowDeriv q)^[m]` for functions agreeing on an open set `J`. -/
theorem multiscaleSlowDeriv_iterate_congrOn {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {q : ℝ → ℝ} :
    ∀ (m : ℕ) {f g : ℝ × ℝ → ℝ}, EqOn f g J →
      ∀ {p : ℝ × ℝ}, p ∈ J →
        (multiscaleSlowDeriv q)^[m] f p = (multiscaleSlowDeriv q)^[m] g p
  | 0, _, _, hfg, _, hp => hfg hp
  | m + 1, f, g, hfg, p, hp => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact multiscaleSlowDeriv_congrOn hJ hp fun r hr ↦
      multiscaleSlowDeriv_iterate_congrOn hJ m hfg hr

/-- Smoothness of `(twoScaleD0 k₀)^[m] f` on an open planar domain `J`. -/
theorem contDiffOn_twoScaleD0_iterate {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {k₀ : ℝ} :
    ∀ (m : ℕ) {n r : ℕ} {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ r f J → n + m ≤ r →
      ContDiffOn ℝ n ((twoScaleD0 k₀)^[m] f) J
  | 0, _, _, _, hf, hnr => hf.of_le (by exact_mod_cast hnr)
  | m + 1, n, r, f, hf, hnr => by
    rw [Function.iterate_succ_apply']
    exact contDiffOn_twoScaleD0 hJ (contDiffOn_twoScaleD0_iterate hJ m hf (by omega)) le_rfl

/-- Smoothness of `(multiscaleSlowDeriv q)^[m] f` on an open planar domain `J`. -/
theorem contDiffOn_multiscaleSlowDeriv_iterate {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {q : ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Prod.snd '' J)) :
    ∀ (m : ℕ) {n r : ℕ} {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ r f J → n + m ≤ r →
      ContDiffOn ℝ n ((multiscaleSlowDeriv q)^[m] f) J
  | 0, _, _, _, hf, hnr => hf.of_le (by exact_mod_cast hnr)
  | m + 1, n, r, f, hf, hnr => by
    rw [Function.iterate_succ_apply']
    exact contDiffOn_multiscaleSlowDeriv hJ (hq.of_le (by simp))
      (contDiffOn_multiscaleSlowDeriv_iterate hJ hq m hf (by omega)) le_rfl

/-- Additivity of `(twoScaleD0 k₀)^[m]` on an open planar domain `J`. -/
theorem twoScaleD0_iterate_add {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {k₀ : ℝ} :
    ∀ (m : ℕ) {f g : ℝ × ℝ → ℝ}, ContDiffOn ℝ m f J → ContDiffOn ℝ m g J →
      ∀ {p : ℝ × ℝ}, p ∈ J →
        (twoScaleD0 k₀)^[m] (fun r ↦ f r + g r) p =
          (twoScaleD0 k₀)^[m] f p + (twoScaleD0 k₀)^[m] g p
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, f, g, hf, hg, p, hp => by
    have hmf := contDiffOn_twoScaleD0_iterate (k₀ := k₀) (n := 1) (r := m + 1) hJ m hf (by omega)
    have hmg := contDiffOn_twoScaleD0_iterate (k₀ := k₀) (n := 1) (r := m + 1) hJ m hg (by omega)
    have hcongr : EqOn ((twoScaleD0 k₀)^[m] (fun r ↦ f r + g r))
        (fun r ↦ (twoScaleD0 k₀)^[m] f r + (twoScaleD0 k₀)^[m] g r) J := fun r hr ↦
      twoScaleD0_iterate_add hJ m (hf.of_le (by exact_mod_cast Nat.le_succ m))
        (hg.of_le (by exact_mod_cast Nat.le_succ m)) hr
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      twoScaleD0_congrOn hJ hp hcongr, twoScaleD0_add hJ hmf hmg hp]

/-- Homogeneity of `(twoScaleD0 k₀)^[m]` under constant scalar multiplication. -/
theorem twoScaleD0_iterate_const_mul {J : Set (ℝ × ℝ)} (hJ : IsOpen J) (k₀ c : ℝ) :
    ∀ (m : ℕ) (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ}, p ∈ J →
      (twoScaleD0 k₀)^[m] (fun r ↦ c * f r) p = c * (twoScaleD0 k₀)^[m] f p
  | 0, _, _, _ => rfl
  | m + 1, f, p, hp => by
    have hcongr : EqOn ((twoScaleD0 k₀)^[m] (fun r ↦ c * f r))
        (fun r ↦ c * (twoScaleD0 k₀)^[m] f r) J :=
      fun r hr ↦ twoScaleD0_iterate_const_mul hJ k₀ c m f hr
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      twoScaleD0_congrOn hJ hp hcongr, twoScaleD0_const_mul]

/-- Additivity of `(multiscaleSlowDeriv q)^[m]` on an open planar domain `J`. -/
theorem multiscaleSlowDeriv_iterate_add {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {q : ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Prod.snd '' J)) :
    ∀ (m : ℕ) {f g : ℝ × ℝ → ℝ}, ContDiffOn ℝ m f J → ContDiffOn ℝ m g J →
      ∀ {p : ℝ × ℝ}, p ∈ J →
        (multiscaleSlowDeriv q)^[m] (fun r ↦ f r + g r) p =
          (multiscaleSlowDeriv q)^[m] f p + (multiscaleSlowDeriv q)^[m] g p
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, f, g, hf, hg, p, hp => by
    have hmf := contDiffOn_multiscaleSlowDeriv_iterate (n := 1) (r := m + 1) hJ hq m hf (by omega)
    have hmg := contDiffOn_multiscaleSlowDeriv_iterate (n := 1) (r := m + 1) hJ hq m hg (by omega)
    have hcongr : EqOn ((multiscaleSlowDeriv q)^[m] (fun r ↦ f r + g r))
        (fun r ↦ (multiscaleSlowDeriv q)^[m] f r + (multiscaleSlowDeriv q)^[m] g r) J :=
      fun r hr ↦
        multiscaleSlowDeriv_iterate_add hJ hq m (hf.of_le (by exact_mod_cast Nat.le_succ m))
          (hg.of_le (by exact_mod_cast Nat.le_succ m)) hr
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      multiscaleSlowDeriv_congrOn hJ hp hcongr, multiscaleSlowDeriv_add hJ hmf hmg hp]

/-- Homogeneity of `(multiscaleSlowDeriv q)^[m]` under constant scalar multiplication. -/
theorem multiscaleSlowDeriv_iterate_const_mul (q : ℝ → ℝ) (c : ℝ) :
    ∀ (m : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      (multiscaleSlowDeriv q)^[m] (fun r ↦ c * f r) p = c * (multiscaleSlowDeriv q)^[m] f p
  | 0, _, _ => rfl
  | m + 1, f, p => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (multiscaleSlowDeriv q)^[m] (fun r ↦ c * f r) =
          fun r ↦ c * (multiscaleSlowDeriv q)^[m] f r from
        funext fun r ↦ multiscaleSlowDeriv_iterate_const_mul q c m f r,
      multiscaleSlowDeriv_const_mul]

private lemma twoScaleD0_multiscaleSlowDeriv_iterate_comm {J : Set (ℝ × ℝ)} (hJ : IsOpen J)
    {k₀ : ℝ} {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q (Prod.snd '' J)) :
    ∀ (m : ℕ) {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ (m + 1 : ℕ) f J → ∀ {p : ℝ × ℝ}, p ∈ J →
      twoScaleD0 k₀ ((multiscaleSlowDeriv q)^[m] f) p =
        (multiscaleSlowDeriv q)^[m] (twoScaleD0 k₀ f) p
  | 0, _, _, _, _ => rfl
  | m + 1, f, hf, p, hp => by
    have hmf : ContDiffOn ℝ 2 ((multiscaleSlowDeriv q)^[m] f) J :=
      contDiffOn_multiscaleSlowDeriv_iterate (n := 2) (r := m + 2) hJ hq m hf (by omega)
    have hcongr : EqOn (twoScaleD0 k₀ ((multiscaleSlowDeriv q)^[m] f))
        ((multiscaleSlowDeriv q)^[m] (twoScaleD0 k₀ f)) J := fun r hr ↦
      twoScaleD0_multiscaleSlowDeriv_iterate_comm hJ hq m
        (hf.of_le (by exact_mod_cast Nat.le_succ (m + 1))) hr
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      twoScaleD0_multiscaleSlowDeriv_comm hJ hmf hp, multiscaleSlowDeriv_congrOn hJ hp hcongr]

private lemma twoScaleD0_iterate_multiscaleSlowDeriv_iterate_comm {J : Set (ℝ × ℝ)}
    (hJ : IsOpen J) {k₀ : ℝ} {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q (Prod.snd '' J)) :
    ∀ (n m : ℕ) {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ (n + m : ℕ) f J → ∀ {p : ℝ × ℝ}, p ∈ J →
      (twoScaleD0 k₀)^[n] ((multiscaleSlowDeriv q)^[m] f) p =
        (multiscaleSlowDeriv q)^[m] ((twoScaleD0 k₀)^[n] f) p
  | 0, _, _, _, _, _ => rfl
  | n + 1, m, f, hf, p, hp => by
    have hcongr : EqOn ((twoScaleD0 k₀)^[n] ((multiscaleSlowDeriv q)^[m] f))
        ((multiscaleSlowDeriv q)^[m] ((twoScaleD0 k₀)^[n] f)) J := fun r hr ↦
      twoScaleD0_iterate_multiscaleSlowDeriv_iterate_comm hJ hq n m
        (hf.of_le (by exact_mod_cast (by omega : n + m ≤ n + 1 + m))) hr
    have hnf : ContDiffOn ℝ (m + 1 : ℕ) ((twoScaleD0 k₀)^[n] f) J :=
      contDiffOn_twoScaleD0_iterate (n := m + 1) (r := n + 1 + m) hJ n hf (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      twoScaleD0_congrOn hJ hp hcongr,
      twoScaleD0_multiscaleSlowDeriv_iterate_comm hJ hq m hnf hp]

/-- Taylor jet expansion of `(twoScaleDerivOp k₀ ε q)^[2] (H ε)` at `ε = 0`. -/
theorem taylorJetCoeff_twoScaleDerivOp_two {Iε : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {k₀ : ℝ} {q : ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Prod.snd '' J)) {H : ℝ → ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J)) {p : ℝ × ℝ} (hp : p ∈ J) :
    let c : ℕ → ℝ × ℝ → ℝ := fun j q' ↦ taylorJetCoeff j (fun ε ↦ H ε q')
    (taylorJetCoeff 0 (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[2] (H ε) p) =
        (twoScaleD0 k₀)^[2] (c 0) p) ∧
    (taylorJetCoeff 1 (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[2] (H ε) p) =
        (twoScaleD0 k₀)^[2] (c 1) p + 2 * twoScaleD0 k₀ (multiscaleSlowDeriv q (c 0)) p) ∧
    (∀ j : ℕ, taylorJetCoeff (j + 2) (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[2] (H ε) p) =
        (twoScaleD0 k₀)^[2] (c (j + 2)) p +
          2 * twoScaleD0 k₀ (multiscaleSlowDeriv q (c (j + 1))) p +
          (multiscaleSlowDeriv q)^[2] (c j) p) := by
  intro c
  let H1 : ℝ → ℝ × ℝ → ℝ := fun ε ↦ twoScaleDerivOp k₀ ε q (H ε)
  have hH1 : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H1 a.1 a.2) (Iε ×ˢ J) :=
    contDiffOn_twoScaleDerivOp_param hIε hJ hq hH
  have hc : ∀ m, ContDiffOn ℝ ∞ (c m) J := fun m ↦ contDiffOn_taylorJetCoeff hIε h0 hJ hH m
  have hc_inf : ∀ m (r : ℕ), ContDiffOn ℝ r (c m) J := fun m r ↦ (hc m).of_le (by simp)
  have heq0 : EqOn (fun q' ↦ taylorJetCoeff 0 (fun ε ↦ H1 ε q')) (twoScaleD0 k₀ (c 0)) J :=
    fun _ _ ↦ taylorJetCoeff_twoScaleDerivOp_zero
  have heq_succ : ∀ m, EqOn (fun q' ↦ taylorJetCoeff (m + 1) (fun ε ↦ H1 ε q'))
      (fun q' ↦ twoScaleD0 k₀ (c (m + 1)) q' + multiscaleSlowDeriv q (c m) q') J := fun m _ hq' ↦
    taylorJetCoeff_twoScaleDerivOp_succ hIε h0 hJ hH hq'
  have hit : ∀ ε q', (twoScaleDerivOp k₀ ε q)^[2] (H ε) q' = twoScaleDerivOp k₀ ε q (H1 ε) q' :=
    fun _ _ ↦ by rw [Function.iterate_succ_apply', Function.iterate_one]
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · simp_rw [hit]
    rw [taylorJetCoeff_twoScaleDerivOp_zero, twoScaleD0_congrOn hJ hp heq0,
      Function.iterate_succ_apply', Function.iterate_one]
  · simp_rw [hit]
    rw [taylorJetCoeff_twoScaleDerivOp_succ hIε h0 hJ hH1 hp,
      twoScaleD0_congrOn hJ hp (heq_succ 0), multiscaleSlowDeriv_congrOn hJ hp heq0,
      twoScaleD0_add hJ (contDiffOn_twoScaleD0 hJ (hc_inf 1 2) le_rfl)
        (contDiffOn_multiscaleSlowDeriv hJ (hq.of_le (by simp)) (hc_inf 0 2) le_rfl) hp,
      twoScaleD0_multiscaleSlowDeriv_comm hJ (hc_inf 0 2) hp, Function.iterate_succ_apply',
      Function.iterate_one]
    ring
  · simp_rw [hit]
    rw [taylorJetCoeff_twoScaleDerivOp_succ hIε h0 hJ hH1 hp,
      twoScaleD0_congrOn hJ hp (heq_succ (j + 1)),
      twoScaleD0_add hJ (contDiffOn_twoScaleD0 hJ (hc_inf (j + 2) 2) le_rfl)
        (contDiffOn_multiscaleSlowDeriv hJ (hq.of_le (by simp)) (hc_inf (j + 1) 2) le_rfl) hp,
      twoScaleD0_multiscaleSlowDeriv_comm hJ (hc_inf (j + 1) 2) hp,
      multiscaleSlowDeriv_congrOn hJ hp (heq_succ j),
      multiscaleSlowDeriv_add hJ (contDiffOn_twoScaleD0 hJ (hc_inf (j + 1) 2) le_rfl)
        (contDiffOn_multiscaleSlowDeriv hJ (hq.of_le (by simp)) (hc_inf j 2) le_rfl) hp,
      Function.iterate_succ_apply', Function.iterate_one,
      Function.iterate_succ_apply', Function.iterate_one]
    ring

/-- Taylor jet expansion of `(twoScaleDerivOp k₀ ε q)^[4] (H ε)` at `ε = 0`. -/
theorem taylorJetCoeff_twoScaleDerivOp_four {Iε : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    {J : Set (ℝ × ℝ)} (hJ : IsOpen J) {k₀ : ℝ} {q : ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Prod.snd '' J)) {H : ℝ → ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J)) {p : ℝ × ℝ} (hp : p ∈ J) :
    let c : ℕ → ℝ × ℝ → ℝ := fun j q' ↦ taylorJetCoeff j (fun ε ↦ H ε q')
    let D0 := twoScaleD0 k₀
    let D1 := multiscaleSlowDeriv q
    (taylorJetCoeff 0 (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[4] (H ε) p) = D0^[4] (c 0) p) ∧
    (taylorJetCoeff 1 (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[4] (H ε) p) =
        D0^[4] (c 1) p + 4 * D0^[3] (D1 (c 0)) p) ∧
    (taylorJetCoeff 2 (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[4] (H ε) p) =
        D0^[4] (c 2) p + 4 * D0^[3] (D1 (c 1)) p + 6 * D0^[2] (D1^[2] (c 0)) p) ∧
    (taylorJetCoeff 3 (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[4] (H ε) p) =
        D0^[4] (c 3) p + 4 * D0^[3] (D1 (c 2)) p + 6 * D0^[2] (D1^[2] (c 1)) p +
          4 * D0 (D1^[3] (c 0)) p) ∧
    (taylorJetCoeff 4 (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[4] (H ε) p) =
        D0^[4] (c 4) p + 4 * D0^[3] (D1 (c 3)) p + 6 * D0^[2] (D1^[2] (c 2)) p +
          4 * D0 (D1^[3] (c 1)) p + D1^[4] (c 0) p) := by
  intro c D0 D1
  let H1 : ℝ → ℝ × ℝ → ℝ := fun ε ↦ twoScaleDerivOp k₀ ε q (H ε)
  let H2 : ℝ → ℝ × ℝ → ℝ := fun ε ↦ twoScaleDerivOp k₀ ε q (H1 ε)
  have hH1 : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H1 a.1 a.2) (Iε ×ˢ J) :=
    contDiffOn_twoScaleDerivOp_param hIε hJ hq hH
  have hH2 : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H2 a.1 a.2) (Iε ×ˢ J) :=
    contDiffOn_twoScaleDerivOp_param hIε hJ hq hH1
  have h2_eq : ∀ ε q', (twoScaleDerivOp k₀ ε q)^[2] (H ε) q' = H2 ε q' :=
    fun _ _ ↦ by rw [Function.iterate_succ_apply', Function.iterate_one]
  have h4_eq : ∀ ε q', (twoScaleDerivOp k₀ ε q)^[4] (H ε) q' =
      (twoScaleDerivOp k₀ ε q)^[2] (H2 ε) q' := fun ε q' ↦ by
    change (twoScaleDerivOp k₀ ε q)^[2 + 2] (H ε) q' = _
    rw [Function.iterate_add_apply, show (twoScaleDerivOp k₀ ε q)^[2] (H ε) = H2 ε from
      funext (h2_eq ε)]
  have hc : ∀ m (r : ℕ), ContDiffOn ℝ r (c m) J := fun m r ↦
    (contDiffOn_taylorJetCoeff hIε h0 hJ hH m).of_le (by simp)
  have cd0 : ∀ {n r : ℕ} {f}, ContDiffOn ℝ r f J → n + 2 ≤ r → ContDiffOn ℝ n (D0^[2] f) J :=
    fun hf hnr ↦ contDiffOn_twoScaleD0_iterate hJ 2 hf hnr
  have cd1 : ∀ {n r : ℕ} {f}, ContDiffOn ℝ r f J → n + 1 ≤ r → ContDiffOn ℝ n (D1 f) J :=
    fun hf hnr ↦ contDiffOn_multiscaleSlowDeriv hJ (hq.of_le (by simp)) hf hnr
  have cd1_2 : ∀ {n r : ℕ} {f}, ContDiffOn ℝ r f J → n + 2 ≤ r → ContDiffOn ℝ n (D1^[2] f) J :=
    fun hf hnr ↦ contDiffOn_multiscaleSlowDeriv_iterate hJ hq 2 hf hnr
  have d0 : EqOn (fun q' ↦ taylorJetCoeff 0 (fun ε ↦ H2 ε q')) (D0^[2] (c 0)) J := fun q' hq' ↦ by
    have h := (taylorJetCoeff_twoScaleDerivOp_two hIε h0 hJ (k₀ := k₀) hq hH hq').1
    rwa [show (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[2] (H ε) q') = fun ε ↦ H2 ε q' from
      funext fun ε ↦ h2_eq ε q'] at h
  have d1 : EqOn (fun q' ↦ taylorJetCoeff 1 (fun ε ↦ H2 ε q'))
      (fun q' ↦ D0^[2] (c 1) q' + 2 * D0 (D1 (c 0)) q') J := fun q' hq' ↦ by
    have h := (taylorJetCoeff_twoScaleDerivOp_two hIε h0 hJ (k₀ := k₀) hq hH hq').2.1
    rwa [show (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[2] (H ε) q') = fun ε ↦ H2 ε q' from
      funext fun ε ↦ h2_eq ε q'] at h
  have ds : ∀ j, EqOn (fun q' ↦ taylorJetCoeff (j + 2) (fun ε ↦ H2 ε q'))
      (fun q' ↦ D0^[2] (c (j + 2)) q' + 2 * D0 (D1 (c (j + 1))) q' + D1^[2] (c j) q') J :=
    fun j q' hq' ↦ by
      have h := (taylorJetCoeff_twoScaleDerivOp_two hIε h0 hJ (k₀ := k₀) hq hH hq').2.2 j
      rwa [show (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[2] (H ε) q') = fun ε ↦ H2 ε q' from
        funext fun ε ↦ h2_eq ε q'] at h
  have t2 := taylorJetCoeff_twoScaleDerivOp_two hIε h0 hJ (k₀ := k₀) hq hH2 hp
  have cd0_1 : ∀ {n r : ℕ} {f}, ContDiffOn ℝ r f J → n + 1 ≤ r → ContDiffOn ℝ n (D0 f) J :=
    fun hf hnr ↦ contDiffOn_twoScaleD0 hJ hf hnr
  have hD0_22 : ∀ f q', D0^[2] (D0^[2] f) q' = D0^[4] f q' := fun f q' ↦ by
    change D0^[2] (D0^[2] f) q' = D0^[2 + 2] f q'; rw [Function.iterate_add_apply]
  have hD0_21 : ∀ j, D0^[2] (D0 (D1 (c j))) p = D0^[3] (D1 (c j)) p := fun j ↦ by
    change D0^[2] (D0^[1] (D1 (c j))) p = D0^[2 + 1] (D1 (c j)) p
    rw [Function.iterate_add_apply]
  have hD1_12 : ∀ j, D0 (D1 (D0^[2] (c j))) p = D0^[3] (D1 (c j)) p := fun j ↦ by
    have hcongr : EqOn (D1 (D0^[2] (c j))) (D0^[2] (D1 (c j))) J := fun r hr ↦
      (twoScaleD0_iterate_multiscaleSlowDeriv_iterate_comm hJ hq 2 1 (hc j 3) hr).symm
    dsimp only [D0, D1]
    rw [twoScaleD0_congrOn hJ hp hcongr]
    change D0^[1] (D0^[2] (D1 (c j))) p = D0^[1 + 2] (D1 (c j)) p
    rw [Function.iterate_add_apply]
  have hD01_22 : ∀ j, D0 (D1 (D1^[2] (c j))) p = D0 (D1^[3] (c j)) p := fun j ↦ by
    change D0 (D1^[1] (D1^[2] (c j))) p = D0 (D1^[1 + 2] (c j)) p
    rw [Function.iterate_add_apply]
  have hD12_01 : ∀ j, D1^[2] (D0 (D1 (c j))) p = D0 (D1^[3] (c j)) p := fun j ↦ by
    rw [← twoScaleD0_multiscaleSlowDeriv_iterate_comm hJ hq 2 (cd1 (hc j 4) le_rfl) hp]
    change D0 (D1^[2] (D1^[1] (c j))) p = D0 (D1^[2 + 1] (c j)) p
    rw [Function.iterate_add_apply]
  have hD1_22 : ∀ f q', D1^[2] (D1^[2] f) q' = D1^[4] f q' := fun f q' ↦ by
    change D1^[2] (D1^[2] f) q' = D1^[2 + 2] f q'; rw [Function.iterate_add_apply]
  have hD02_sum1 : ∀ j, D0^[2] (fun r ↦ D0^[2] (c (j + 1)) r + 2 * D0 (D1 (c j)) r) p =
      D0^[4] (c (j + 1)) p + 2 * D0^[3] (D1 (c j)) p := fun j ↦ by
    rw [twoScaleD0_iterate_add hJ 2 (cd0 (hc (j + 1) 4) le_rfl)
        (contDiffOn_const.mul (cd0_1 (cd1 (hc j 4) le_rfl) le_rfl)) hp,
      twoScaleD0_iterate_const_mul hJ k₀ 2 2 _ hp, hD0_22, hD0_21]
  have hD02_sum2 : ∀ j,
      D0^[2] (fun r ↦ D0^[2] (c (j + 2)) r + 2 * D0 (D1 (c (j + 1))) r + D1^[2] (c j) r) p =
        D0^[4] (c (j + 2)) p + 2 * D0^[3] (D1 (c (j + 1))) p + D0^[2] (D1^[2] (c j)) p :=
    fun j ↦ by
      rw [twoScaleD0_iterate_add hJ 2
          ((cd0 (hc (j + 2) 4) le_rfl).add
            (contDiffOn_const.mul (cd0_1 (cd1 (hc (j + 1) 4) le_rfl) le_rfl)))
          (cd1_2 (hc j 4) le_rfl) hp,
        twoScaleD0_iterate_add hJ 2 (cd0 (hc (j + 2) 4) le_rfl)
          (contDiffOn_const.mul (cd0_1 (cd1 (hc (j + 1) 4) le_rfl) le_rfl)) hp,
        twoScaleD0_iterate_const_mul hJ k₀ 2 2 _ hp, hD0_22, hD0_21]
  have hD1_sum1 : ∀ j, D0 (D1 (fun r ↦ D0^[2] (c (j + 1)) r + 2 * D0 (D1 (c j)) r)) p =
      D0^[3] (D1 (c (j + 1))) p + 2 * D0^[2] (D1^[2] (c j)) p := fun j ↦ by
    have heq : EqOn (D1 (fun r ↦ D0^[2] (c (j + 1)) r + 2 * D0 (D1 (c j)) r))
        (fun r ↦ D1 (D0^[2] (c (j + 1))) r + 2 * D1 (D0 (D1 (c j))) r) J := fun r hr ↦ by
      dsimp only [D0, D1]
      rw [multiscaleSlowDeriv_add hJ (cd0 (n := 1) (hc (j + 1) 4) (by omega))
          (contDiffOn_const.mul (cd0_1 (n := 1) (cd1 (n := 2) (hc j 4) (by omega)) (by omega)))
          hr,
        multiscaleSlowDeriv_const_mul]
    have hc12 : EqOn (D1 (D0 (D1 (c j)))) (D0 (D1^[2] (c j))) J := fun r hr ↦ by
      dsimp only [D0, D1]
      rw [← twoScaleD0_multiscaleSlowDeriv_comm hJ (cd1 (n := 2) (hc j 3) le_rfl) hr,
        Function.iterate_succ_apply', Function.iterate_one]
    dsimp only [D0, D1]
    rw [twoScaleD0_congrOn hJ hp heq,
      twoScaleD0_add hJ (cd1 (n := 1) (cd0 (n := 2) (hc (j + 1) 4) le_rfl) (by omega))
        (contDiffOn_const.mul (cd1 (n := 1) (cd0_1 (n := 2) (cd1 (n := 3) (hc j 4) le_rfl)
          (by omega)) (by omega))) hp,
      twoScaleD0_const_mul,
      show twoScaleD0 k₀ (D1 (D0^[2] (c (j + 1)))) p = D0 (D1 (D0^[2] (c (j + 1)))) p from rfl,
      hD1_12, twoScaleD0_congrOn hJ hp hc12,
      show twoScaleD0 k₀ (D0 (D1^[2] (c j))) p = D0^[2] (D1^[2] (c j)) p from by
        change D0 (D0^[1] (D1^[2] (c j))) p = D0^[2] (D1^[2] (c j)) p
        rw [← Function.iterate_succ_apply' D0 1 (D1^[2] (c j))]
      ]
  have hD1_sum2 : ∀ j,
      D0 (D1 (fun r ↦ D0^[2] (c (j + 2)) r + 2 * D0 (D1 (c (j + 1))) r + D1^[2] (c j) r)) p =
        D0^[3] (D1 (c (j + 2))) p + 2 * D0^[2] (D1^[2] (c (j + 1))) p + D0 (D1^[3] (c j)) p :=
    fun j ↦ by
      have heq : EqOn
          (D1 (fun r ↦ D0^[2] (c (j + 2)) r + 2 * D0 (D1 (c (j + 1))) r + D1^[2] (c j) r))
          (fun r ↦ (D1 (D0^[2] (c (j + 2))) r + 2 * D1 (D0 (D1 (c (j + 1)))) r) +
            D1 (D1^[2] (c j)) r) J := fun r hr ↦ by
        dsimp only [D0, D1]
        rw [multiscaleSlowDeriv_add hJ
            ((cd0 (n := 1) (hc (j + 2) 5) (by omega)).add
              (contDiffOn_const.mul (cd0_1 (n := 1) (cd1 (n := 2) (hc (j + 1) 5) (by omega))
                (by omega))))
            (cd1_2 (n := 1) (hc j 5) (by omega)) hr,
          multiscaleSlowDeriv_add hJ (cd0 (n := 1) (hc (j + 2) 5) (by omega))
            (contDiffOn_const.mul (cd0_1 (n := 1) (cd1 (n := 2) (hc (j + 1) 5) (by omega))
              (by omega))) hr,
          multiscaleSlowDeriv_const_mul]
      have hc12 : EqOn (D1 (D0 (D1 (c (j + 1))))) (D0 (D1^[2] (c (j + 1)))) J := fun r hr ↦ by
        dsimp only [D0, D1]
        rw [← twoScaleD0_multiscaleSlowDeriv_comm hJ (cd1 (n := 2) (hc (j + 1) 5) (by omega)) hr,
          Function.iterate_succ_apply', Function.iterate_one]
      dsimp only [D0, D1]
      rw [twoScaleD0_congrOn hJ hp heq,
        twoScaleD0_add hJ
          ((cd1 (n := 1) (cd0 (n := 2) (hc (j + 2) 5) (by omega)) (by omega)).add
            (contDiffOn_const.mul (cd1 (n := 1) (cd0_1 (n := 2) (cd1 (n := 3) (hc (j + 1) 5)
              (by omega)) (by omega)) (by omega))))
          (cd1 (n := 1) (cd1_2 (n := 2) (hc j 5) (by omega)) (by omega)) hp,
        twoScaleD0_add hJ (cd1 (n := 1) (cd0 (n := 2) (hc (j + 2) 5) (by omega)) (by omega))
          (contDiffOn_const.mul (cd1 (n := 1) (cd0_1 (n := 2) (cd1 (n := 3) (hc (j + 1) 5)
            (by omega)) (by omega)) (by omega))) hp,
        twoScaleD0_const_mul,
        show twoScaleD0 k₀ (D1 (D0^[2] (c (j + 2)))) p = D0 (D1 (D0^[2] (c (j + 2)))) p from rfl,
        hD1_12, twoScaleD0_congrOn hJ hp hc12,
        show twoScaleD0 k₀ (D1 (D1^[2] (c j))) p = D0 (D1 (D1^[2] (c j))) p from rfl,
        hD01_22]
      rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [h4_eq]
    rw [t2.1, twoScaleD0_iterate_congrOn hJ 2 d0 hp, hD0_22]
  · simp_rw [h4_eq]
    rw [t2.2.1, twoScaleD0_iterate_congrOn hJ 2 d1 hp, hD02_sum1 0,
      twoScaleD0_congrOn hJ hp (fun r hr ↦ multiscaleSlowDeriv_congrOn hJ hr d0),
      show twoScaleD0 k₀ (fun r ↦ multiscaleSlowDeriv q (D0^[2] (c 0)) r) p =
        D0 (D1 (D0^[2] (c 0))) p from rfl,
      hD1_12 0]
    ring
  · simp_rw [h4_eq]
    rw [t2.2.2 0, twoScaleD0_iterate_congrOn hJ 2 (ds 0) hp, hD02_sum2 0,
      twoScaleD0_congrOn hJ hp (fun r hr ↦ multiscaleSlowDeriv_congrOn hJ hr d1),
      show twoScaleD0 k₀
          (fun r ↦ multiscaleSlowDeriv q (fun q' ↦ D0^[2] (c 1) q' + 2 * D0 (D1 (c 0)) q') r) p =
        D0 (D1 fun r ↦ D0^[2] (c (0 + 1)) r + 2 * D0 (D1 (c 0)) r) p from rfl,
      hD1_sum1 0, multiscaleSlowDeriv_iterate_congrOn hJ 2 d0 hp,
      twoScaleD0_iterate_multiscaleSlowDeriv_iterate_comm hJ hq 2 2 (hc 0 4) hp]
    ring
  · simp_rw [h4_eq]
    rw [t2.2.2 1, twoScaleD0_iterate_congrOn hJ 2 (ds 1) hp, hD02_sum2 1,
      twoScaleD0_congrOn hJ hp (fun r hr ↦ multiscaleSlowDeriv_congrOn hJ hr (ds 0)),
      show twoScaleD0 k₀
          (fun r ↦ multiscaleSlowDeriv q (fun q' ↦ D0^[2] (c (0 + 2)) q' +
            2 * D0 (D1 (c (0 + 1))) q' + D1^[2] (c 0) q') r) p =
        D0 (D1 fun r ↦ D0^[2] (c (0 + 2)) r +
          2 * D0 (D1 (c (0 + 1))) r + D1^[2] (c 0) r) p from rfl,
      hD1_sum2 0, multiscaleSlowDeriv_iterate_congrOn hJ 2 d1 hp,
      multiscaleSlowDeriv_iterate_add hJ hq 2 (cd0 (n := 2) (hc 1 4) le_rfl)
        (contDiffOn_const.mul (cd0_1 (n := 2) (cd1 (n := 3) (hc 0 4) (by omega)) (by omega))) hp,
      multiscaleSlowDeriv_iterate_const_mul,
      twoScaleD0_iterate_multiscaleSlowDeriv_iterate_comm hJ hq 2 2 (hc 1 4) hp, hD12_01 0]
    ring
  · simp_rw [h4_eq]
    rw [t2.2.2 2, twoScaleD0_iterate_congrOn hJ 2 (ds 2) hp, hD02_sum2 2,
      twoScaleD0_congrOn hJ hp (fun r hr ↦ multiscaleSlowDeriv_congrOn hJ hr (ds 1)),
      show twoScaleD0 k₀
          (fun r ↦ multiscaleSlowDeriv q (fun q' ↦ D0^[2] (c (1 + 2)) q' +
            2 * D0 (D1 (c (1 + 1))) q' + D1^[2] (c 1) q') r) p =
        D0 (D1 fun r ↦ D0^[2] (c (1 + 2)) r +
          2 * D0 (D1 (c (1 + 1))) r + D1^[2] (c 1) r) p from rfl,
      hD1_sum2 1, multiscaleSlowDeriv_iterate_congrOn hJ 2 (ds 0) hp,
      multiscaleSlowDeriv_iterate_add hJ hq 2
        ((cd0 (n := 2) (hc 2 5) (by omega)).add
          (contDiffOn_const.mul (cd0_1 (n := 2) (cd1 (n := 3) (hc 1 5) (by omega)) (by omega))))
        (cd1_2 (n := 2) (hc 0 5) (by omega)) hp,
      multiscaleSlowDeriv_iterate_add hJ hq 2 (cd0 (n := 2) (hc 2 5) (by omega))
        (contDiffOn_const.mul (cd0_1 (n := 2) (cd1 (n := 3) (hc 1 5) (by omega)) (by omega))) hp,
      multiscaleSlowDeriv_iterate_const_mul,
      twoScaleD0_iterate_multiscaleSlowDeriv_iterate_comm hJ hq 2 2 (hc 2 4) hp,
      hD12_01 1, hD1_22]
    ring

/-- Evaluates `(twoScaleD0 k₀)^[m] f (Z, X)` as `k₀^m ∂_Z^m f(Z, X)`. -/
theorem twoScaleD0_iterate_fst {JX : Set ℝ} (k₀ : ℝ) :
    ∀ (m : ℕ) {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ m f (Set.univ ×ˢ JX) → ∀ {Z X : ℝ}, X ∈ JX →
      (twoScaleD0 k₀)^[m] f (Z, X) = k₀ ^ m * iteratedDeriv m (fun z ↦ f (z, X)) Z
  | 0, _, _, _, _, _ => by simp
  | m + 1, f, hf, Z, X, hX => by
    have hcongr : ∀ z : ℝ, (twoScaleD0 k₀)^[m] f (z, X) =
        k₀ ^ m * iteratedDeriv m (fun y ↦ f (y, X)) z := fun z ↦
      twoScaleD0_iterate_fst k₀ m (hf.of_le (by exact_mod_cast Nat.le_succ m)) hX
    rw [Function.iterate_succ_apply', twoScaleD0, partialFst_def, iteratedDeriv_succ]
    change k₀ * deriv (fun z ↦ (twoScaleD0 k₀)^[m] f (z, X)) Z = _
    simp_rw [hcongr, deriv_const_mul_field]
    rw [pow_succ', mul_assoc]

/-- Evaluates `(twoScaleD0 k₀)^[m]` on a separable product `(Z, X) ↦ a X * b Z`. -/
theorem twoScaleD0_iterate_sep (k₀ : ℝ) (a b : ℝ → ℝ) :
    ∀ (m : ℕ), ContDiff ℝ m b → ∀ (p : ℝ × ℝ),
      (twoScaleD0 k₀)^[m] (fun r ↦ a r.2 * b r.1) p = a p.2 * (k₀ ^ m * iteratedDeriv m b p.1)
  | 0, _, _ => by simp
  | m + 1, hb, p => by
    have hcongr : (fun z ↦ (twoScaleD0 k₀)^[m] (fun r ↦ a r.2 * b r.1) (z, p.2)) =
        fun z ↦ a p.2 * (k₀ ^ m * iteratedDeriv m b z) := funext fun z ↦
      twoScaleD0_iterate_sep k₀ a b m (hb.of_le (by exact_mod_cast Nat.le_succ m)) (z, p.2)
    rw [Function.iterate_succ_apply', twoScaleD0, partialFst_def, iteratedDeriv_succ]
    change k₀ * deriv (fun z ↦ (twoScaleD0 k₀)^[m] (fun r ↦ a r.2 * b r.1) (z, p.2)) p.1 = _
    rw [hcongr, deriv_const_mul_field, deriv_const_mul_field, pow_succ']; ring

/-- Evaluates `multiscaleSlowDeriv q` on a separable product `(Z, X) ↦ a X * b Z`. -/
theorem multiscaleSlowDeriv_sep (q a b : ℝ → ℝ) {p : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a p.2) :
    multiscaleSlowDeriv q (fun r ↦ a r.2 * b r.1) p =
      (q p.2 * a p.2) * deriv b p.1 + deriv a p.2 * b p.1 := by
  simp only [multiscaleSlowDeriv, partialFst_def, partialSnd_def]
  change q p.2 * deriv (fun z ↦ a p.2 * b z) p.1 + deriv (fun x ↦ a x * b p.1) p.2 = _
  rw [deriv_const_mul_field, deriv_mul_const ha]; ring

/-- Taylor jet expansion (`O(ε⁰)`–`O(ε⁴)`) of `ε ↦ V'(h ε)` at `ε = 0` via Faà di Bruno. -/
theorem taylorJetCoeff_comp_deriv4 {Iε : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    {V' V'' V''' V'''' V''''' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y) (hV4 : ∀ y, HasDerivAt V'''' (V''''' y) y)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h Iε) :
    let c := fun j ↦ taylorJetCoeff j h
    taylorJetCoeff 0 (fun ε ↦ V' (h ε)) = V' (c 0) ∧
    taylorJetCoeff 1 (fun ε ↦ V' (h ε)) = V'' (c 0) * c 1 ∧
    taylorJetCoeff 2 (fun ε ↦ V' (h ε)) = V'' (c 0) * c 2 + (1 / 2 : ℝ) * V''' (c 0) * c 1 ^ 2 ∧
    taylorJetCoeff 3 (fun ε ↦ V' (h ε)) =
      V'' (c 0) * c 3 + V''' (c 0) * c 1 * c 2 + (1 / 6 : ℝ) * V'''' (c 0) * c 1 ^ 3 ∧
    taylorJetCoeff 4 (fun ε ↦ V' (h ε)) =
      V'' (c 0) * c 4 + V''' (c 0) * (c 1 * c 3 + (1 / 2 : ℝ) * c 2 ^ 2) +
        (1 / 2 : ℝ) * V'''' (c 0) * c 1 ^ 2 * c 2 + (1 / 24 : ℝ) * V''''' (c 0) * c 1 ^ 4 := by
  intro c
  have hhd : ∀ m ε, ε ∈ Iε →
      HasDerivAt (iteratedDeriv m h) (iteratedDeriv (m + 1) h ε) ε := fun m ε hε ↦ by
    have hca : ContDiffAt ℝ (1 + m : ℕ) h ε :=
      (hh.contDiffAt (hIε.mem_nhds hε)).of_le (by simp)
    exact hasDerivAt_iteratedDeriv_of_lt hca (by omega)
  have hdh : ∀ ε ∈ Iε, HasDerivAt h (iteratedDeriv 1 h ε) ε := fun ε hε ↦ by
    simpa only [iteratedDeriv_zero, zero_add] using hhd 0 ε hε
  have hd0 : ∀ ε ∈ Iε, HasDerivAt (fun t ↦ V' (h t))
      (V'' (h ε) * iteratedDeriv 1 h ε) ε := fun ε hε ↦ (hV1 (h ε)).comp ε (hdh ε hε)
  have hd1 : ∀ ε ∈ Iε, HasDerivAt (fun t ↦ V'' (h t) * iteratedDeriv 1 h t)
      (V''' (h ε) * iteratedDeriv 1 h ε ^ 2 + V'' (h ε) * iteratedDeriv 2 h ε) ε := fun ε hε ↦ by
    have ha := (hV2 (h ε)).comp ε (hdh ε hε)
    have hb := hhd 1 ε hε
    refine (ha.fun_mul hb).congr_deriv ?_; simp only [Function.comp_apply]; ring
  have hd2 : ∀ ε ∈ Iε, HasDerivAt
      (fun t ↦ V''' (h t) * iteratedDeriv 1 h t ^ 2 + V'' (h t) * iteratedDeriv 2 h t)
      (V'''' (h ε) * iteratedDeriv 1 h ε ^ 3 +
        3 * V''' (h ε) * iteratedDeriv 1 h ε * iteratedDeriv 2 h ε +
        V'' (h ε) * iteratedDeriv 3 h ε) ε := fun ε hε ↦ by
    have ha := (hV3 (h ε)).comp ε (hdh ε hε)
    have hb := (hhd 1 ε hε).fun_pow 2
    have hc := (hV2 (h ε)).comp ε (hdh ε hε)
    have hd := hhd 2 ε hε
    refine ((ha.fun_mul hb).fun_add (hc.fun_mul hd)).congr_deriv ?_
    simp only [Function.comp_apply]; ring
  have hd3 : HasDerivAt
      (fun t ↦ V'''' (h t) * iteratedDeriv 1 h t ^ 3 +
        3 * V''' (h t) * iteratedDeriv 1 h t * iteratedDeriv 2 h t +
        V'' (h t) * iteratedDeriv 3 h t)
      (V''''' (h 0) * iteratedDeriv 1 h 0 ^ 4 +
        6 * V'''' (h 0) * iteratedDeriv 1 h 0 ^ 2 * iteratedDeriv 2 h 0 +
        V''' (h 0) * (3 * iteratedDeriv 2 h 0 ^ 2 + 4 * iteratedDeriv 1 h 0 * iteratedDeriv 3 h 0) +
        V'' (h 0) * iteratedDeriv 4 h 0) 0 := by
    have h0' := hdh 0 h0
    have h1' := hhd 1 0 h0
    have h2' := hhd 2 0 h0
    have h3' := hhd 3 0 h0
    have ha := ((hV4 (h 0)).comp 0 h0').fun_mul (h1'.fun_pow 3)
    have hb := ((((hV3 (h 0)).comp 0 h0').const_mul 3).fun_mul h1').fun_mul h2'
    have hc := ((hV2 (h 0)).comp 0 h0').fun_mul h3'
    refine ((ha.fun_add hb).fun_add hc).congr_deriv ?_; simp only [Function.comp_apply]; ring
  have ev1 : deriv (fun t ↦ V' (h t)) =ᶠ[𝓝 0] fun t ↦ V'' (h t) * iteratedDeriv 1 h t := by
    filter_upwards [hIε.mem_nhds h0] with t ht; exact (hd0 t ht).deriv
  have ev2 : iteratedDeriv 2 (fun t ↦ V' (h t)) =ᶠ[𝓝 0]
      fun t ↦ V''' (h t) * iteratedDeriv 1 h t ^ 2 + V'' (h t) * iteratedDeriv 2 h t := by
    have hev : deriv (deriv (fun t ↦ V' (h t))) =ᶠ[𝓝 0]
        fun t ↦ V''' (h t) * iteratedDeriv 1 h t ^ 2 + V'' (h t) * iteratedDeriv 2 h t := by
      filter_upwards [hIε.mem_nhds h0, ev1.eventuallyEq_nhds] with t ht h1t
      rw [h1t.deriv_eq]; exact (hd1 t ht).deriv
    filter_upwards [hev] with t ht; rw [iteratedDeriv_succ, iteratedDeriv_one]; exact ht
  have ev3 : iteratedDeriv 3 (fun t ↦ V' (h t)) =ᶠ[𝓝 0]
      fun t ↦ V'''' (h t) * iteratedDeriv 1 h t ^ 3 +
        3 * V''' (h t) * iteratedDeriv 1 h t * iteratedDeriv 2 h t +
        V'' (h t) * iteratedDeriv 3 h t := by
    have hev : deriv (iteratedDeriv 2 (fun t ↦ V' (h t))) =ᶠ[𝓝 0]
        fun t ↦ V'''' (h t) * iteratedDeriv 1 h t ^ 3 +
          3 * V''' (h t) * iteratedDeriv 1 h t * iteratedDeriv 2 h t +
          V'' (h t) * iteratedDeriv 3 h t := by
      filter_upwards [hIε.mem_nhds h0, ev2.eventuallyEq_nhds] with t ht h2t
      rw [h2t.deriv_eq]; exact (hd2 t ht).deriv
    filter_upwards [hev] with t ht; rw [iteratedDeriv_succ]; exact ht
  have hc0 : h 0 = c 0 := by simp [c, taylorJetCoeff]
  have hc1 : iteratedDeriv 1 h 0 = c 1 := by simp [c, taylorJetCoeff]
  have hc2 : iteratedDeriv 2 h 0 = 2 * c 2 := by simp [c, taylorJetCoeff]
  have hc3 : iteratedDeriv 3 h 0 = 6 * c 3 := by
    simp only [c, taylorJetCoeff, show (3 : ℕ).factorial = 6 by decide]; norm_num; ring
  have hc4 : iteratedDeriv 4 h 0 = 24 * c 4 := by
    simp only [c, taylorJetCoeff, show (4 : ℕ).factorial = 24 by decide]; norm_num; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [taylorJetCoeff, hc0]
  · rw [taylorJetCoeff, iteratedDeriv_one, (hd0 0 h0).deriv, hc0, hc1]; norm_num
  · rw [taylorJetCoeff, ev2.eq_of_nhds, hc0, hc1, hc2]; norm_num; ring
  · rw [taylorJetCoeff, ev3.eq_of_nhds, hc0, hc1, hc2, hc3,
      show (3 : ℕ).factorial = 6 by decide]; norm_num; ring
  · rw [taylorJetCoeff, iteratedDeriv_succ, ev3.deriv_eq, hd3.deriv, hc0, hc1, hc2, hc3, hc4,
      show (4 : ℕ).factorial = 24 by decide]; norm_num; ring

end MultiscaleTaylorJet

end Papers.arxiv_2602_05680
