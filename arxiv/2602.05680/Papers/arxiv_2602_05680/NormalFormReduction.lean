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
public import Papers.arxiv_2602_05680.NormalFormJets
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
# Appendix B Multiscale Reduction: Orders `O(ε⁰)` through `O(ε³)` (`(B-1)`–`(B-2)`)

Formalizes the smoothness and `O(ε⁰)`–`O(ε³)` Taylor-jet multiscale reduction in Appendix B
(`\label{mod-reduction}`, `(B-1)`–`(B-2)`) of `arXiv:2602.05680`:
1. Smoothness of `multiscaleAnsatz` on `Iε ×ˢ (Set.univ ×ˢ JX)` (`contDiffOn_multiscaleAnsatz`),
   together with open-domain iterated-derivative helpers (`contDiffOn_deriv_open`,
   `contDiff_deriv_infty_red`, `contDiffOn_iteratedDeriv_open`, `contDiff_iteratedDeriv_infty_red`).
2. `O(ε⁰)` (`taylorJetCoeff_twoScaleResidual_0`), `O(ε¹)` (`taylorJetCoeff_twoScaleResidual_1`,
   `taylorJetCoeff_twoScaleResidual_1_eq_zero`), and `O(ε²)`
   (`taylorJetCoeff_twoScaleResidual_2_expand`, `taylorJetCoeff_twoScaleResidual_2`,
   `order2_jet_solvable_iff`, `order2_jet_solution_of_xi3`).
3. `O(ε³)` (`taylorJetCoeff_twoScaleResidual_3_expand`, `taylorJetCoeff_twoScaleResidual_3`,
   `order3_jet_solution_of_chain`, `order3_jet_solution_of_chain_zero`, `order3_xi4_exists_of_xi3`,
   `order3_xi3k_exists_iff_actionDeriv2_eq_zero`).

All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Smoothness of `multiscaleAnsatz` and Operator Calculus Helpers -/

section SmoothnessAndHelpers

/-- Joint smoothness of `(ε, (Z, X)) ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε Z X` on
`Iε ×ˢ (Set.univ ×ˢ JX)`. -/
theorem contDiffOn_multiscaleAnsatz {Iε I JX : Set ℝ} {k₀ : ℝ} {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX)
    {w₂ w₃ w₄ : ℝ → ℝ → ℝ}
    (hw₂ : ContDiffOn ℝ ∞ (Function.uncurry w₂) (Set.univ ×ˢ JX))
    (hw₃ : ContDiffOn ℝ ∞ (Function.uncurry w₃) (Set.univ ×ˢ JX))
    (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) :
    ContDiffOn ℝ ∞
      (fun a : ℝ × ℝ × ℝ ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ a.1 a.2.1 a.2.2)
      (Iε ×ˢ (Set.univ ×ˢ JX)) := by
  have hq' : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ q a.2.2) (Iε ×ˢ (Set.univ ×ˢ JX)) :=
    hq.comp (contDiffOn_snd.comp contDiffOn_snd fun _ ha ↦ ha.2) fun _ ha ↦ ha.2.2
  have hZ : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ a.2.1) (Iε ×ˢ (Set.univ ×ˢ JX)) :=
    contDiffOn_fst.comp contDiffOn_snd fun _ ha ↦ ha.2
  have hû : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ û (k₀ + a.1 * q a.2.2) a.2.1)
      (Iε ×ˢ (Set.univ ×ˢ JX)) :=
    hu.comp ((contDiffOn_const.add (contDiffOn_fst.mul hq')).prodMk hZ)
      fun a ha ↦ ⟨hmap a.1 ha.1 a.2.2 ha.2.2, Set.mem_univ _⟩
  have hc₂ : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ w₂ a.2.1 a.2.2) (Iε ×ˢ (Set.univ ×ˢ JX)) :=
    hw₂.comp contDiffOn_snd fun _ ha ↦ ha.2
  have hc₃ : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ w₃ a.2.1 a.2.2) (Iε ×ˢ (Set.univ ×ˢ JX)) :=
    hw₃.comp contDiffOn_snd fun _ ha ↦ ha.2
  have hc₄ : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ w₄ a.2.1 a.2.2) (Iε ×ˢ (Set.univ ×ˢ JX)) :=
    hw₄.comp contDiffOn_snd fun _ ha ↦ ha.2
  refine (hû.add ((contDiffOn_fst.pow 2).mul
    ((hc₂.add (contDiffOn_fst.mul hc₃)).add ((contDiffOn_fst.pow 2).mul hc₄)))).congr
    fun a _ ↦ ?_
  rw [multiscaleAnsatz_apply]

theorem contDiffOn_twoScaleDerivOp_param_iterate {Iε : Set ℝ} (hIε : IsOpen Iε)
    {J : Set (ℝ × ℝ)} (hJ : IsOpen J) (k₀ : ℝ) {q : ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Prod.snd '' J)) :
    ∀ (m : ℕ) {H : ℝ → ℝ × ℝ → ℝ},
      ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ J) →
      ContDiffOn ℝ ∞
        (fun a : ℝ × ℝ × ℝ ↦ (twoScaleDerivOp k₀ a.1 q)^[m] (H a.1) a.2) (Iε ×ˢ J)
  | 0, _, hH => by simpa using hH
  | m + 1, H, hH => by
    have ih := contDiffOn_twoScaleDerivOp_param_iterate hIε hJ k₀ hq m hH
    have hstep := contDiffOn_twoScaleDerivOp_param hIε hJ (k₀ := k₀) hq
      (H := fun ε p ↦ (twoScaleDerivOp k₀ ε q)^[m] (H ε) p) ih
    exact hstep.congr fun a _ ↦ by rw [Function.iterate_succ_apply']

theorem snd_image_univ_prod (JX : Set ℝ) :
    Prod.snd '' ((Set.univ : Set ℝ) ×ˢ JX) = JX := by ext x; simp

theorem familyMixedDeriv_iteratedDeriv_snd_red {n m r : ℕ} (û : ℝ → ℝ → ℝ) (k z : ℝ) :
    iteratedDeriv r (familyMixedDeriv û n m k) z = familyMixedDeriv û n (m + r) k z := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ',
      show deriv (familyMixedDeriv û n m k) = familyMixedDeriv û n (m + 1) k from
        funext fun w ↦ (familyMixedDeriv_succ_snd û n m k w).symm,
      ih, show m + 1 + r = m + (r + 1) by omega]

theorem iteratedDeriv_deriv_eq_succ_red (f : ℝ → ℝ) (m : ℕ) (z : ℝ) :
    iteratedDeriv m (deriv f) z = iteratedDeriv (m + 1) f z :=
  congrFun (iteratedDeriv_succ' (n := m) (f := f)).symm z

theorem twoScaleD0_iterate_eq_of_slice {JX : Set ℝ} {k₀ : ℝ} {m : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f (Set.univ ×ˢ JX)) {X : ℝ} (hX : X ∈ JX)
    {g : ℝ → ℝ} (hg : ∀ z, f (z, X) = g z) (Z : ℝ) :
    (twoScaleD0 k₀)^[m] f (Z, X) = k₀ ^ m * iteratedDeriv m g Z := by
  rw [twoScaleD0_iterate_fst k₀ m hf hX, show (fun z ↦ f (z, X)) = g from funext hg]

theorem contDiffOn_iteratedDeriv_open {JX : Set ℝ} (hJX : IsOpen JX) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f JX) (m : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv m f) JX :=
  contDiffOn_infty.2 fun r x hx ↦
    (contDiffAt_iteratedDeriv_of_le (k := m) (m := r)
      ((hf.contDiffAt (hJX.mem_nhds hx)).of_le (by simp))).contDiffWithinAt

theorem contDiffOn_deriv_open {JX : Set ℝ} (hJX : IsOpen JX) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f JX) : ContDiffOn ℝ ∞ (deriv f) JX := by
  simpa only [iteratedDeriv_one] using contDiffOn_iteratedDeriv_open hJX hf 1

theorem contDiff_iteratedDeriv_infty_red {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) :=
  contDiff_infty.2 fun n ↦
    contDiff_iteratedDeriv_of_le (k := m) (m := n) (hf.of_le (by simp))

theorem contDiff_deriv_infty_red {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  simpa only [iteratedDeriv_one] using contDiff_iteratedDeriv_infty_red hf 1

theorem contDiff_familyMixedDeriv_infty_red {I : Set ℝ} (hI : IsOpen I) {k₀ : ℝ} (hk : k₀ ∈ I)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ)) (n m : ℕ) :
    ContDiff ℝ ∞ (familyMixedDeriv û n m k₀) :=
  contDiff_infty.2 fun r ↦
    contDiff_familyMixedDeriv_slice hI hk (hu.of_le (by simp)) (r := r) (n := n) (m := m) le_rfl

theorem contDiff_slice_w {JX : Set ℝ} {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ JX)) {X : ℝ} (hX : X ∈ JX) :
    ContDiff ℝ ∞ (fun z ↦ w z X) :=
  contDiffOn_univ.1 (hw.comp (contDiffOn_id.prodMk contDiffOn_const) fun z _ ↦
    ⟨Set.mem_univ z, hX⟩)

theorem contDiffOn_sep {JX : Set ℝ} {n : WithTop ℕ∞} {a b : ℝ → ℝ}
    (ha : ContDiffOn ℝ n a JX) (hb : ContDiff ℝ n b) :
    ContDiffOn ℝ n (fun r : ℝ × ℝ ↦ a r.2 * b r.1) ((Set.univ : Set ℝ) ×ˢ JX) :=
  (ha.comp (contDiffOn_snd (s := (Set.univ : Set ℝ) ×ˢ JX)) fun _ hr ↦ hr.2).mul
    (hb.contDiffOn.comp (contDiffOn_fst (s := (Set.univ : Set ℝ) ×ˢ JX))
      fun _ _ ↦ Set.mem_univ _)

theorem iteratedDeriv_add_infty {m : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : ℝ) :
    iteratedDeriv m (fun w ↦ f w + g w) z = iteratedDeriv m f z + iteratedDeriv m g z :=
  iteratedDeriv_fun_add (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt

theorem iteratedDeriv_add_cmul {m : ℕ} {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : ℝ) :
    iteratedDeriv m (fun w ↦ a * f w + b * g w) z =
      a * iteratedDeriv m f z + b * iteratedDeriv m g z := by
  rw [iteratedDeriv_add_infty (contDiff_const.mul hf) (contDiff_const.mul hg) z,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

theorem multiscaleSlowDeriv_fst (q b : ℝ → ℝ) (p : ℝ × ℝ) :
    multiscaleSlowDeriv q (fun r ↦ b r.1) p = q p.2 * deriv b p.1 := by
  have h := multiscaleSlowDeriv_sep q (fun _ ↦ (1 : ℝ)) b (differentiableAt_const (1 : ℝ)) (p := p)
  simp only [one_mul, mul_one, deriv_const', zero_mul, add_zero] at h
  exact h

theorem multiscaleSlowDeriv_iterate2_sep {JX : Set ℝ} (hJX : IsOpen JX)
    {q a b : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX) (ha : ContDiffOn ℝ ∞ a JX)
    (hb : ContDiff ℝ ∞ b) {Z X : ℝ} (hX : X ∈ JX) :
    (multiscaleSlowDeriv q)^[2] (fun r ↦ a r.2 * b r.1) (Z, X) =
      (q X ^ 2 * a X) * iteratedDeriv 2 b Z +
      (2 * q X * deriv a X + deriv q X * a X) * deriv b Z +
      iteratedDeriv 2 a X * b Z := by
  have hΩ : IsOpen ((Set.univ : Set ℝ) ×ˢ JX) := isOpen_univ.prod hJX
  have hcongr : EqOn (multiscaleSlowDeriv q (fun r ↦ a r.2 * b r.1))
      (fun r ↦ (q r.2 * a r.2) * deriv b r.1 + deriv a r.2 * b r.1) (Set.univ ×ˢ JX) :=
    fun r hr ↦ multiscaleSlowDeriv_sep q a b
      ((ha.contDiffAt (hJX.mem_nhds hr.2)).differentiableAt (by simp))
  have hc1 : ContDiffOn ℝ 1 (fun r : ℝ × ℝ ↦ (q r.2 * a r.2) * deriv b r.1) (Set.univ ×ˢ JX) :=
    contDiffOn_sep ((hq.mul ha).of_le (by simp))
      ((contDiff_deriv_infty_red hb).of_le (by simp))
  have hc2 : ContDiffOn ℝ 1 (fun r : ℝ × ℝ ↦ deriv a r.2 * b r.1) (Set.univ ×ˢ JX) :=
    contDiffOn_sep ((contDiffOn_deriv_open hJX ha).of_le (by simp)) (hb.of_le (by simp))
  have hdq : HasDerivAt q (deriv q X) X :=
    ((hq.contDiffAt (hJX.mem_nhds hX)).differentiableAt (by simp)).hasDerivAt
  have hda : HasDerivAt a (deriv a X) X :=
    ((ha.contDiffAt (hJX.mem_nhds hX)).differentiableAt (by simp)).hasDerivAt
  have hdqa : HasDerivAt (fun x ↦ q x * a x) (deriv q X * a X + q X * deriv a X) X :=
    hdq.fun_mul hda
  have hda' : DifferentiableAt ℝ (deriv a) X :=
    ((contDiffOn_deriv_open hJX ha).contDiffAt (hJX.mem_nhds hX)).differentiableAt (by simp)
  rw [Function.iterate_succ_apply', Function.iterate_one,
    multiscaleSlowDeriv_congrOn hΩ ⟨Set.mem_univ Z, hX⟩ hcongr,
    multiscaleSlowDeriv_add hΩ hc1 hc2 ⟨Set.mem_univ Z, hX⟩,
    multiscaleSlowDeriv_sep q (fun x ↦ q x * a x) (deriv b) hdqa.differentiableAt,
    multiscaleSlowDeriv_sep q (deriv a) b hda', hdqa.deriv,
    show deriv (deriv b) Z = iteratedDeriv 2 b Z by rw [iteratedDeriv_succ, iteratedDeriv_one],
    show deriv (deriv a) X = iteratedDeriv 2 a X by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  ring

theorem multiscaleSlowDeriv_iterate3_q_mul {JX : Set ℝ} (hJX : IsOpen JX)
    {q b : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX) (hb : ContDiff ℝ ∞ b) {Z X : ℝ} (hX : X ∈ JX) :
    (multiscaleSlowDeriv q)^[3] (fun r ↦ q r.2 * b r.1) (Z, X) =
      q X ^ 4 * iteratedDeriv 3 b Z +
      6 * q X ^ 2 * deriv q X * iteratedDeriv 2 b Z +
      (3 * deriv q X ^ 2 + 4 * q X * iteratedDeriv 2 q X) * deriv b Z +
      iteratedDeriv 3 q X * b Z := by
  have hΩ : IsOpen ((Set.univ : Set ℝ) ×ˢ JX) := isOpen_univ.prod hJX
  have hq1 : ContDiffOn ℝ ∞ (deriv q) JX := contDiffOn_deriv_open hJX hq
  have hq2 : ContDiffOn ℝ ∞ (iteratedDeriv 2 q) JX := contDiffOn_iteratedDeriv_open hJX hq 2
  have hb1 : ContDiff ℝ ∞ (deriv b) := contDiff_deriv_infty_red hb
  have hb2 : ContDiff ℝ ∞ (iteratedDeriv 2 b) := contDiff_iteratedDeriv_infty_red hb 2
  have hcongr : EqOn ((multiscaleSlowDeriv q)^[2] (fun r ↦ q r.2 * b r.1))
      (fun r ↦ (q r.2 ^ 3 * iteratedDeriv 2 b r.1 + (3 * q r.2 * deriv q r.2) * deriv b r.1) +
        iteratedDeriv 2 q r.2 * b r.1) (Set.univ ×ˢ JX) := fun r hr ↦ by
    rw [multiscaleSlowDeriv_iterate2_sep hJX hq hq hb hr.2]; ring
  have hc1 : ContDiffOn ℝ 1 (fun r : ℝ × ℝ ↦ q r.2 ^ 3 * iteratedDeriv 2 b r.1)
      (Set.univ ×ˢ JX) := contDiffOn_sep ((hq.pow 3).of_le (by simp)) (hb2.of_le (by simp))
  have hc2 : ContDiffOn ℝ 1 (fun r : ℝ × ℝ ↦ (3 * q r.2 * deriv q r.2) * deriv b r.1)
      (Set.univ ×ˢ JX) :=
    contDiffOn_sep (((contDiffOn_const.mul hq).mul hq1).of_le (by simp)) (hb1.of_le (by simp))
  have hc3 : ContDiffOn ℝ 1 (fun r : ℝ × ℝ ↦ iteratedDeriv 2 q r.2 * b r.1)
      (Set.univ ×ˢ JX) := contDiffOn_sep (hq2.of_le (by simp)) (hb.of_le (by simp))
  have hdq0 : HasDerivAt q (deriv q X) X :=
    ((hq.contDiffAt (hJX.mem_nhds hX)).differentiableAt (by simp)).hasDerivAt
  have hdq1 : HasDerivAt (deriv q) (iteratedDeriv 2 q X) X := by
    have h := ((hq1.contDiffAt (hJX.mem_nhds hX)).differentiableAt (by simp)).hasDerivAt
    rwa [show deriv (deriv q) X = iteratedDeriv 2 q X by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
  have hdq2 : HasDerivAt (iteratedDeriv 2 q) (iteratedDeriv 3 q X) X := by
    have h := ((hq2.contDiffAt (hJX.mem_nhds hX)).differentiableAt (by simp)).hasDerivAt
    rwa [show deriv (iteratedDeriv 2 q) X = iteratedDeriv 3 q X by rw [← iteratedDeriv_succ]] at h
  have hd_pow3 : HasDerivAt (fun x ↦ q x ^ 3) (3 * q X ^ 2 * deriv q X) X :=
    (hdq0.fun_pow 3).congr_deriv (by ring)
  have hd_prod : HasDerivAt (fun x ↦ 3 * q x * deriv q x)
      (3 * deriv q X ^ 2 + 3 * q X * iteratedDeriv 2 q X) X :=
    ((hdq0.const_mul 3).fun_mul hdq1).congr_deriv (by ring)
  rw [Function.iterate_succ_apply',
    multiscaleSlowDeriv_congrOn hΩ ⟨Set.mem_univ Z, hX⟩ hcongr,
    multiscaleSlowDeriv_add hΩ (hc1.add hc2) hc3 ⟨Set.mem_univ Z, hX⟩,
    multiscaleSlowDeriv_add hΩ hc1 hc2 ⟨Set.mem_univ Z, hX⟩,
    multiscaleSlowDeriv_sep q (fun x ↦ q x ^ 3) (iteratedDeriv 2 b) hd_pow3.differentiableAt,
    multiscaleSlowDeriv_sep q (fun x ↦ 3 * q x * deriv q x) (deriv b) hd_prod.differentiableAt,
    multiscaleSlowDeriv_sep q (iteratedDeriv 2 q) b hdq2.differentiableAt,
    hd_pow3.deriv, hd_prod.deriv, hdq2.deriv,
    show deriv (iteratedDeriv 2 b) Z = iteratedDeriv 3 b Z by rw [← iteratedDeriv_succ],
    show deriv (deriv b) Z = iteratedDeriv 2 b Z by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  ring

theorem multiscaleSlowDeriv_iterate_fst_eq {JX : Set ℝ} (hJX : IsOpen JX)
    {q b : ℝ → ℝ} (m : ℕ) {p : ℝ × ℝ} (hp : p ∈ (Set.univ : Set ℝ) ×ˢ JX) :
    (multiscaleSlowDeriv q)^[m + 1] (fun r ↦ b r.1) p =
      (multiscaleSlowDeriv q)^[m] (fun r ↦ q r.2 * deriv b r.1) p := by
  rw [Function.iterate_succ_apply]
  exact multiscaleSlowDeriv_iterate_congrOn (isOpen_univ.prod hJX) m
    (fun r _ ↦ multiscaleSlowDeriv_fst q b r) hp

theorem rescaledLinOp_add_red {σ k₀ : ℝ} {V'' û₀ f g : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (z : ℝ) :
    rescaledLinOp σ k₀ V'' û₀ (fun w ↦ f w + g w) z =
      rescaledLinOp σ k₀ V'' û₀ f z + rescaledLinOp σ k₀ V'' û₀ g z := by
  simp only [rescaledLinOp_apply]
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,
    iteratedDeriv_fun_add (hf.of_le (by norm_num)).contDiffAt (hg.of_le (by norm_num)).contDiffAt]
  ring

theorem rescaledLinOp_sub_red {σ k₀ : ℝ} {V'' û₀ f g : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (z : ℝ) :
    rescaledLinOp σ k₀ V'' û₀ (fun w ↦ f w - g w) z =
      rescaledLinOp σ k₀ V'' û₀ f z - rescaledLinOp σ k₀ V'' û₀ g z := by
  simp only [rescaledLinOp_apply]
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,
    iteratedDeriv_fun_sub (hf.of_le (by norm_num)).contDiffAt (hg.of_le (by norm_num)).contDiffAt]
  ring

theorem rescaledLinOp_const_mul_red (σ k₀ c : ℝ) (V'' û₀ f : ℝ → ℝ) (z : ℝ) :
    rescaledLinOp σ k₀ V'' û₀ (fun w ↦ c * f w) z = c * rescaledLinOp σ k₀ V'' û₀ f z := by
  simp only [rescaledLinOp_apply, iteratedDeriv_const_mul_field]; ring

theorem contDiff_succ_of_hasDerivAt {n : ℕ} {f f' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ContDiff ℝ n f') :
    ContDiff ℝ (n + 1 : ℕ) f :=
  (contDiff_succ_iff_deriv (n := (n : ℕ∞ω))).2
    ⟨fun y ↦ (hf y).differentiableAt, by simp, by
      rwa [show deriv f = f' from funext fun y ↦ (hf y).deriv]⟩

theorem eventuallyEq_iteratedDeriv_comp {Iε : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    {V' V'' V''' : ℝ → ℝ} (hV1 : ∀ y, HasDerivAt V' (V'' y) y)
    (hV2 : ∀ y, HasDerivAt V'' (V''' y) y) {h : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h Iε) :
    (iteratedDeriv 1 (fun ε ↦ V' (h ε)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε ↦ V'' (h ε) * iteratedDeriv 1 h ε) ∧
    (iteratedDeriv 2 (fun ε ↦ V' (h ε)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε ↦ V''' (h ε) * iteratedDeriv 1 h ε ^ 2 + V'' (h ε) * iteratedDeriv 2 h ε) := by
  have hhd : ∀ m ε, ε ∈ Iε →
      HasDerivAt (iteratedDeriv m h) (iteratedDeriv (m + 1) h ε) ε := fun m ε hε ↦
    hasDerivAt_iteratedDeriv_of_lt
      ((hh.contDiffAt (hIε.mem_nhds hε)).of_le (by simp)) (Nat.lt_succ_self m)
  have hdh : ∀ ε ∈ Iε, HasDerivAt h (iteratedDeriv 1 h ε) ε := fun ε hε ↦ by
    simpa only [iteratedDeriv_zero, zero_add] using hhd 0 ε hε
  have ev1 : iteratedDeriv 1 (fun ε ↦ V' (h ε)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε ↦ V'' (h ε) * iteratedDeriv 1 h ε := by
    filter_upwards [hIε.mem_nhds h0] with ε hε
    rw [iteratedDeriv_one]; exact ((hV1 (h ε)).comp ε (hdh ε hε)).deriv
  have ev2 : iteratedDeriv 2 (fun ε ↦ V' (h ε)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε ↦ V''' (h ε) * iteratedDeriv 1 h ε ^ 2 + V'' (h ε) * iteratedDeriv 2 h ε := by
    filter_upwards [hIε.mem_nhds h0, ev1.eventuallyEq_nhds] with ε hε h1ε
    rw [iteratedDeriv_succ, h1ε.deriv_eq]
    exact ((((hV2 (h ε)).comp ε (hdh ε hε)).fun_mul (hhd 1 ε hε)).congr_deriv
      (by simp only [Function.comp_apply]; ring)).deriv
  exact ⟨ev1, ev2⟩

theorem contDiffAt_comp_hasDeriv_four {Iε : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    {V' V'' V''' V'''' V''''' : ℝ → ℝ} (hV1 : ∀ y, HasDerivAt V' (V'' y) y)
    (hV2 : ∀ y, HasDerivAt V'' (V''' y) y) (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y)
    (hV4 : ∀ y, HasDerivAt V'''' (V''''' y) y) {h : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h Iε) :
    ContDiffAt ℝ 3 (fun ε ↦ V' (h ε)) 0 ∧
    DifferentiableAt ℝ (iteratedDeriv 3 (fun ε ↦ V' (h ε))) 0 := by
  have hV3_cd : ContDiff ℝ 1 V''' :=
    contDiff_succ_of_hasDerivAt (n := 0) hV3
      (contDiff_zero.2 (continuous_iff_continuousAt.2 fun y ↦ (hV4 y).continuousAt))
  have hV1_cd : ContDiff ℝ 3 V' :=
    contDiff_succ_of_hasDerivAt (n := 2) hV1 (contDiff_succ_of_hasDerivAt (n := 1) hV2 hV3_cd)
  have hhd : ∀ m ε, ε ∈ Iε →
      HasDerivAt (iteratedDeriv m h) (iteratedDeriv (m + 1) h ε) ε := fun m ε hε ↦
    hasDerivAt_iteratedDeriv_of_lt
      ((hh.contDiffAt (hIε.mem_nhds hε)).of_le (by simp)) (Nat.lt_succ_self m)
  have hdh : ∀ ε ∈ Iε, HasDerivAt h (iteratedDeriv 1 h ε) ε := fun ε hε ↦ by
    simpa only [iteratedDeriv_zero, zero_add] using hhd 0 ε hε
  have ev2 := (eventuallyEq_iteratedDeriv_comp hIε h0 hV1 hV2 hh).2
  have ev3 : iteratedDeriv 3 (fun ε ↦ V' (h ε)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε ↦ V'''' (h ε) * iteratedDeriv 1 h ε ^ 3 +
        3 * V''' (h ε) * iteratedDeriv 1 h ε * iteratedDeriv 2 h ε +
        V'' (h ε) * iteratedDeriv 3 h ε := by
    filter_upwards [hIε.mem_nhds h0, ev2.eventuallyEq_nhds] with ε hε h2ε
    rw [iteratedDeriv_succ, h2ε.deriv_eq]
    have ha := ((hV3 (h ε)).comp ε (hdh ε hε)).fun_mul ((hhd 1 ε hε).fun_pow 2)
    have hb := ((hV2 (h ε)).comp ε (hdh ε hε)).fun_mul (hhd 2 ε hε)
    exact ((ha.fun_add hb).congr_deriv (by simp only [Function.comp_apply]; ring)).deriv
  have hd4 : DifferentiableAt ℝ
      (fun ε ↦ V'''' (h ε) * iteratedDeriv 1 h ε ^ 3 +
        3 * V''' (h ε) * iteratedDeriv 1 h ε * iteratedDeriv 2 h ε +
        V'' (h ε) * iteratedDeriv 3 h ε) 0 :=
    ((((hV4 (h 0)).comp 0 (hdh 0 h0)).fun_mul ((hhd 1 0 h0).fun_pow 3)).fun_add
      (((((hV3 (h 0)).comp 0 (hdh 0 h0)).const_mul 3).fun_mul (hhd 1 0 h0)).fun_mul
        (hhd 2 0 h0))).fun_add (((hV2 (h 0)).comp 0 (hdh 0 h0)).fun_mul (hhd 3 0 h0))
      |>.differentiableAt
  exact ⟨hV1_cd.contDiffAt.comp 0 ((hh.contDiffAt (hIε.mem_nhds h0)).of_le (by simp)),
    hd4.congr_of_eventuallyEq ev3⟩

theorem contDiffAt_twoScaleDerivOp_iter_eps {Iε JX : Set ℝ} (hIε : IsOpen Iε)
    (h0 : (0 : ℝ) ∈ Iε) (hJX : IsOpen JX) (k₀ : ℝ) {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX)
    {H : ℝ → ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ (Set.univ ×ˢ JX)))
    (m r : ℕ) (Z : ℝ) {X : ℝ} (hX : X ∈ JX) :
    ContDiffAt ℝ r (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[m] (H ε) (Z, X)) 0 := by
  have hΩ : IsOpen ((Set.univ : Set ℝ) ×ˢ JX) := isOpen_univ.prod hJX
  have hq' : ContDiffOn ℝ ∞ q (Prod.snd '' ((Set.univ : Set ℝ) ×ˢ JX)) := by
    rwa [snd_image_univ_prod]
  have hit := contDiffOn_twoScaleDerivOp_param_iterate hIε hΩ k₀ hq' m hH
  have hslice : ContDiffOn ℝ ∞ (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[m] (H ε) (Z, X)) Iε :=
    hit.comp (contDiffOn_id.prodMk contDiffOn_const) fun ε hε ↦ ⟨hε, Set.mem_univ Z, hX⟩
  exact (hslice.contDiffAt (hIε.mem_nhds h0)).of_le (by simp)

theorem taylorJetCoeff_twoScaleResidual_split {Iε JX : Set ℝ} (hIε : IsOpen Iε)
    (h0 : (0 : ℝ) ∈ Iε) (hJX : IsOpen JX) {σ k₀ : ℝ} {V' : ℝ → ℝ} {q : ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q JX) {H : ℝ → ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ × ℝ ↦ H a.1 a.2) (Iε ×ˢ (Set.univ ×ˢ JX)))
    {m : ℕ} {Z X : ℝ} (hX : X ∈ JX)
    (hVc : ContDiffAt ℝ m (fun ε ↦ V' (H ε (Z, X))) 0)
    (hVd : DifferentiableAt ℝ (iteratedDeriv m (fun ε ↦ V' (H ε (Z, X)))) 0) :
    taylorJetCoeff (m + 1) (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q (H ε) Z X) =
      taylorJetCoeff (m + 1) (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[4] (H ε) (Z, X)) +
      σ * taylorJetCoeff (m + 1) (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[2] (H ε) (Z, X)) +
      taylorJetCoeff (m + 1) (fun ε ↦ V' (H ε (Z, X))) := by
  have hd4 := contDiffAt_twoScaleDerivOp_iter_eps hIε h0 hJX k₀ hq hH 4 (m + 1) Z hX
  have hd2 := contDiffAt_twoScaleDerivOp_iter_eps hIε h0 hJX k₀ hq hH 2 (m + 1) Z hX
  have hfun : (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q (H ε) Z X) = fun ε ↦
      ((twoScaleDerivOp k₀ ε q)^[4] (H ε) (Z, X) +
        σ * (twoScaleDerivOp k₀ ε q)^[2] (H ε) (Z, X)) + V' (H ε (Z, X)) :=
    funext fun ε ↦ twoScaleFourthOrderResidual_apply σ V' k₀ ε q (H ε) Z X
  have hev : iteratedDeriv m (fun ε ↦ V' (H ε (Z, X))) =ᶠ[𝓝 (0 : ℝ)]
      iteratedDeriv m (fun ε ↦ V' (H ε (Z, X))) := EventuallyEq.rfl
  have hadd : taylorJetCoeff (m + 1)
      (fun ε ↦ ((twoScaleDerivOp k₀ ε q)^[4] (H ε) (Z, X) +
          σ * (twoScaleDerivOp k₀ ε q)^[2] (H ε) (Z, X)) + V' (H ε (Z, X))) =
      taylorJetCoeff (m + 1) (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[4] (H ε) (Z, X) +
        σ * (twoScaleDerivOp k₀ ε q)^[2] (H ε) (Z, X)) +
      taylorJetCoeff (m + 1) (fun ε ↦ V' (H ε (Z, X))) := by
    have hcd := hd4.add ((contDiffAt_const (c := σ)).mul hd2)
    have hfd : DifferentiableAt ℝ (iteratedDeriv m
        (fun ε ↦ (twoScaleDerivOp k₀ ε q)^[4] (H ε) (Z, X) +
          σ * (twoScaleDerivOp k₀ ε q)^[2] (H ε) (Z, X))) 0 :=
      (hasDerivAt_iteratedDeriv_of_lt hcd (Nat.lt_succ_self m)).differentiableAt
    have hev_add : iteratedDeriv m
        (fun ε ↦ ((twoScaleDerivOp k₀ ε q)^[4] (H ε) (Z, X) +
            σ * (twoScaleDerivOp k₀ ε q)^[2] (H ε) (Z, X)) + V' (H ε (Z, X))) =ᶠ[𝓝 (0 : ℝ)]
        fun ε ↦ iteratedDeriv m
            (fun t ↦ (twoScaleDerivOp k₀ t q)^[4] (H t) (Z, X) +
              σ * (twoScaleDerivOp k₀ t q)^[2] (H t) (Z, X)) ε +
          iteratedDeriv m (fun t ↦ V' (H t (Z, X))) ε := by
      have hcd_m : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ m
          (fun t ↦ (twoScaleDerivOp k₀ t q)^[4] (H t) (Z, X) +
            σ * (twoScaleDerivOp k₀ t q)^[2] (H t) (Z, X)) ε :=
        (hcd.of_le (by exact_mod_cast Nat.le_succ m)).eventually (by simp)
      filter_upwards [hcd_m, hVc.eventually (by simp)] with ε h1 h2
      exact iteratedDeriv_fun_add h1 h2
    simp only [taylorJetCoeff_apply, iteratedDeriv_succ, hev_add.deriv_eq,
      deriv_fun_add hfd hVd, mul_add]
  rw [hfun, hadd, taylorJetCoeff_add hd4 ((contDiffAt_const (c := σ)).mul hd2),
    taylorJetCoeff_const_mul]

private lemma multiscaleAnsatz_jet_setup {Iε I JX : Set ℝ} (hJX : IsOpen JX) (k₀ : ℝ)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX) {w₂ w₃ w₄ : ℝ → ℝ → ℝ}
    (hw₂ : ContDiffOn ℝ ∞ (Function.uncurry w₂) (Set.univ ×ˢ JX))
    (hw₃ : ContDiffOn ℝ ∞ (Function.uncurry w₃) (Set.univ ×ˢ JX))
    (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) (Z : ℝ) {X : ℝ} (hX : X ∈ JX) :
    ContDiffOn ℝ ∞
      (fun a : ℝ × ℝ × ℝ ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ a.1 a.2.1 a.2.2)
      (Iε ×ˢ (Set.univ ×ˢ JX)) ∧
    IsOpen ((Set.univ : Set ℝ) ×ˢ JX) ∧
    ContDiffOn ℝ ∞ q (Prod.snd '' ((Set.univ : Set ℝ) ×ˢ JX)) ∧
    (Z, X) ∈ (Set.univ : Set ℝ) ×ˢ JX := by
  have hH := contDiffOn_multiscaleAnsatz hu hq hw₂ hw₃ hw₄ hmap
  have hΩ : IsOpen ((Set.univ : Set ℝ) ×ˢ JX) := isOpen_univ.prod hJX
  have hq' : ContDiffOn ℝ ∞ q (Prod.snd '' ((Set.univ : Set ℝ) ×ˢ JX)) := by
    rwa [snd_image_univ_prod]
  exact ⟨hH, hΩ, hq', ⟨Set.mem_univ Z, hX⟩⟩

end SmoothnessAndHelpers

/-! ### 2. `O(ε⁰)`, `O(ε¹)`, and `O(ε²)` Taylor Jets and Fredholm Solvability -/

section OrdersZeroToTwo

/-- **`O(ε⁰)` Taylor jet (`(B-1)`)**: the zeroth `ε`-Taylor coefficient of
`twoScaleFourthOrderResidual` on `multiscaleAnsatz` is `rescaledFourthOrderResidual σ V' k₀ (û k₀)`.
-/
theorem taylorJetCoeff_twoScaleResidual_0 {Iε I JX : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ : ℝ} {V' : ℝ → ℝ} {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX) {w₂ w₃ w₄ : ℝ → ℝ → ℝ}
    (hw₂ : ContDiffOn ℝ ∞ (Function.uncurry w₂) (Set.univ ×ˢ JX))
    (hw₃ : ContDiffOn ℝ ∞ (Function.uncurry w₃) (Set.univ ×ˢ JX))
    (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {Z X : ℝ} (hX : X ∈ JX) :
    taylorJetCoeff 0 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
      (fun p ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε p.1 p.2) Z X) =
      rescaledFourthOrderResidual σ V' k₀ (û k₀) Z := by
  let H : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε p.1 p.2
  obtain ⟨hH, hΩ, hq', hp⟩ :=
    multiscaleAnsatz_jet_setup hJX k₀ hu hq hw₂ hw₃ hw₄ hmap Z hX
  have hc0 : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ JX, taylorJetCoeff 0 (fun ε ↦ H ε p) = û k₀ p.1 :=
    fun p hp' ↦ (taylorJetCoeff_ansatz hIε h0 hI hu
      (q := q) (w₂ := w₂) (w₃ := w₃) (w₄ := w₄) (Z := p.1) (X := p.2)
      (fun ε hε ↦ hmap ε hε p.2 hp'.2)).1
  have hcd0 := contDiffOn_taylorJetCoeff hIε h0 hΩ (H := H) hH 0
  have hd : ∀ m, (twoScaleD0 k₀)^[m] (fun p ↦ taylorJetCoeff 0 (fun ε ↦ H ε p)) (Z, X) =
      k₀ ^ m * iteratedDeriv m (û k₀) Z := fun m ↦
    twoScaleD0_iterate_eq_of_slice (hcd0.of_le (by simp)) hX
      (fun z ↦ hc0 (z, X) ⟨Set.mem_univ z, hX⟩) Z
  have hv4 : (twoScaleDerivOp k₀ 0 q)^[4] (H 0) (Z, X) = k₀ ^ 4 * iteratedDeriv 4 (û k₀) Z := by
    have h4 := (taylorJetCoeff_twoScaleDerivOp_four hIε h0 hΩ (k₀ := k₀) hq' (H := H) hH hp).1
    rw [taylorJetCoeff_zero, hd 4] at h4
    simpa [taylorJetCoeff_zero] using h4
  have hv2 : (twoScaleDerivOp k₀ 0 q)^[2] (H 0) (Z, X) = k₀ ^ 2 * iteratedDeriv 2 (û k₀) Z := by
    have h2 := (taylorJetCoeff_twoScaleDerivOp_two hIε h0 hΩ (k₀ := k₀) hq' (H := H) hH hp).1
    rw [taylorJetCoeff_zero, hd 2] at h2
    simpa [taylorJetCoeff_zero] using h2
  have hv0 : H 0 (Z, X) = û k₀ Z := by simpa [taylorJetCoeff_zero] using hc0 (Z, X) hp
  rw [taylorJetCoeff_zero, twoScaleFourthOrderResidual_apply, rescaledFourthOrderResidual_apply]
  change (twoScaleDerivOp k₀ 0 q)^[4] (H 0) (Z, X) +
    σ * (twoScaleDerivOp k₀ 0 q)^[2] (H 0) (Z, X) + V' (H 0 (Z, X)) = _
  rw [hv4, hv2, hv0]; ring

private lemma taylorJetCoeff_ansatz_eqOn_01 {Iε I JX : Set ℝ} (hIε : IsOpen Iε)
    (h0 : (0 : ℝ) ∈ Iε) (hI : IsOpen I) {k₀ : ℝ} {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    {q : ℝ → ℝ} {w₂ w₃ w₄ : ℝ → ℝ → ℝ}
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I)
    {H : ℝ → ℝ × ℝ → ℝ}
    (hH : H = fun ε p ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε p.1 p.2) :
    EqOn (fun p ↦ taylorJetCoeff 0 (fun ε ↦ H ε p)) (fun p ↦ û k₀ p.1) (Set.univ ×ˢ JX) ∧
      EqOn (fun p ↦ taylorJetCoeff 1 (fun ε ↦ H ε p))
        (fun p ↦ q p.2 * familyMixedDeriv û 1 0 k₀ p.1) (Set.univ ×ˢ JX) := by
  subst hH
  exact ⟨fun p hp' ↦ (taylorJetCoeff_ansatz hIε h0 hI hu (q := q) (w₂ := w₂) (w₃ := w₃) (w₄ := w₄)
      (Z := p.1) (X := p.2) (fun ε hε ↦ hmap ε hε p.2 hp'.2)).1,
   fun p hp' ↦ (taylorJetCoeff_ansatz hIε h0 hI hu (q := q) (w₂ := w₂) (w₃ := w₃) (w₄ := w₄)
      (Z := p.1) (X := p.2) (fun ε hε ↦ hmap ε hε p.2 hp'.2)).2.1⟩

/-- **`O(ε¹)` Taylor jet**: the first `ε`-Taylor coefficient of `twoScaleFourthOrderResidual` on
`multiscaleAnsatz` equals `q X * pdeParamDeriv1 σ k₀ V'' û Z`. -/
theorem taylorJetCoeff_twoScaleResidual_1 {Iε I JX : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ : ℝ} {V' V'' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX) {w₂ w₃ w₄ : ℝ → ℝ → ℝ}
    (hw₂ : ContDiffOn ℝ ∞ (Function.uncurry w₂) (Set.univ ×ˢ JX))
    (hw₃ : ContDiffOn ℝ ∞ (Function.uncurry w₃) (Set.univ ×ˢ JX))
    (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {Z X : ℝ} (hX : X ∈ JX) :
    taylorJetCoeff 1 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
      (fun p ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε p.1 p.2) Z X) =
      q X * pdeParamDeriv1 σ k₀ V'' û Z := by
  let H : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε p.1 p.2
  obtain ⟨hH, hΩ, hq', hp⟩ :=
    multiscaleAnsatz_jet_setup hJX k₀ hu hq hw₂ hw₃ hw₄ hmap Z hX
  have hh_eps : ContDiffOn ℝ ∞ (fun ε ↦ H ε (Z, X)) Iε :=
    hH.comp (contDiffOn_id.prodMk contDiffOn_const) fun ε hε ↦ ⟨hε, Set.mem_univ Z, hX⟩
  have hd_eps : HasDerivAt (fun ε ↦ V' (H ε (Z, X)))
      (V'' (H 0 (Z, X)) * iteratedDeriv 1 (fun ε ↦ H ε (Z, X)) 0) 0 := by
    have hdh := hasDerivAt_iteratedDeriv_of_lt
      ((hh_eps.contDiffAt (hIε.mem_nhds h0)).of_le (by simp)) (k := 0) (n := 1) Nat.zero_lt_one
    rw [iteratedDeriv_zero] at hdh
    exact (hV1 (H 0 (Z, X))).comp 0 hdh
  have hVc : ContDiffAt ℝ 0 (fun ε ↦ V' (H ε (Z, X))) 0 :=
    contDiffAt_zero.2 ⟨Iε, hIε.mem_nhds h0,
      (continuous_iff_continuousAt.2 fun y ↦ (hV1 y).continuousAt).comp_continuousOn
        hh_eps.continuousOn⟩
  have hsplit := taylorJetCoeff_twoScaleResidual_split (σ := σ) (k₀ := k₀) hIε h0 hJX hq hH
    (m := 0) hX hVc (by simpa [iteratedDeriv_zero] using hd_eps.differentiableAt)
  let c : ℕ → ℝ × ℝ → ℝ := fun j p ↦ taylorJetCoeff j (fun ε ↦ H ε p)
  obtain ⟨hc0, hc1⟩ := taylorJetCoeff_ansatz_eqOn_01 hIε h0 hI hu hmap rfl
  have hcd := fun j ↦ contDiffOn_taylorJetCoeff hIε h0 hΩ (H := H) hH j
  have hD1c0 : ∀ z, multiscaleSlowDeriv q (c 0) (z, X) = q X * familyMixedDeriv û 0 1 k₀ z :=
    fun z ↦ by
      rw [multiscaleSlowDeriv_congrOn hΩ ⟨Set.mem_univ z, hX⟩ hc0, multiscaleSlowDeriv_fst,
        familyMixedDeriv_zero_one]
  have hD0m_c1 : ∀ m, (twoScaleD0 k₀)^[m] (c 1) (Z, X) =
      k₀ ^ m * (q X * familyMixedDeriv û 1 m k₀ Z) := fun m ↦ by
    rw [twoScaleD0_iterate_eq_of_slice ((hcd 1).of_le (by simp)) hX
        (fun z ↦ hc1 ⟨Set.mem_univ z, hX⟩) Z]
    dsimp only
    rw [iteratedDeriv_const_mul_field, familyMixedDeriv_iteratedDeriv_snd_red]; simp
  have hD0m_D1c0 : ∀ m, (twoScaleD0 k₀)^[m] (multiscaleSlowDeriv q (c 0)) (Z, X) =
      k₀ ^ m * (q X * familyMixedDeriv û 0 (1 + m) k₀ Z) := fun m ↦ by
    rw [twoScaleD0_iterate_eq_of_slice
        (contDiffOn_multiscaleSlowDeriv hΩ (hq'.of_le (by simp)) ((hcd 0).of_le (by simp)) le_rfl)
        hX hD1c0 Z,
      iteratedDeriv_const_mul_field, familyMixedDeriv_iteratedDeriv_snd_red]
  have hj4 := (taylorJetCoeff_twoScaleDerivOp_four hIε h0 hΩ (k₀ := k₀) hq' (H := H) hH hp).2.1
  have hj2 := (taylorJetCoeff_twoScaleDerivOp_two hIε h0 hΩ (k₀ := k₀) hq' (H := H) hH hp).2.1
  have hD01 := hD0m_D1c0 1; rw [Function.iterate_one, pow_one] at hD01
  have hH0 : H 0 (Z, X) = û k₀ Z := by
    have h0' : taylorJetCoeff 0 (fun ε ↦ H ε (Z, X)) = û k₀ Z := hc0 hp
    rwa [taylorJetCoeff_zero] at h0'
  have hV1_jet : taylorJetCoeff 1 (fun ε ↦ V' (H ε (Z, X))) =
      V'' (û k₀ Z) * (q X * familyMixedDeriv û 1 0 k₀ Z) := by
    have h1 : taylorJetCoeff 1 (fun ε ↦ H ε (Z, X)) = q X * familyMixedDeriv û 1 0 k₀ Z := hc1 hp
    simp only [taylorJetCoeff_apply, Nat.factorial_one, Nat.cast_one, inv_one, one_mul] at h1 ⊢
    rw [iteratedDeriv_one, hd_eps.deriv, hH0, h1]
  rw [hsplit, hj4, hj2, hV1_jet, hD0m_c1 4, hD0m_c1 2, hD0m_D1c0 3, hD01,
    pdeParamDeriv1_apply, rescaledLinOp_apply,
    familyMixedDeriv_iteratedDeriv_snd_red (r := 4),
    familyMixedDeriv_iteratedDeriv_snd_red (r := 2)]
  simp only [Nat.zero_add]; ring

/-- Along a solution family of `(3.2)`, the `O(ε¹)` Taylor jet vanishes identically. -/
theorem taylorJetCoeff_twoScaleResidual_1_eq_zero {Iε I JX : Set ℝ} (hIε : IsOpen Iε)
    (h0 : (0 : ℝ) ∈ Iε) (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ : ℝ} {V' V'' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX) {w₂ w₃ w₄ : ℝ → ℝ → ℝ}
    (hw₂ : ContDiffOn ℝ ∞ (Function.uncurry w₂) (Set.univ ×ˢ JX))
    (hw₃ : ContDiffOn ℝ ∞ (Function.uncurry w₃) (Set.univ ×ˢ JX))
    (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {Z X : ℝ} (hX : X ∈ JX) :
    taylorJetCoeff 1 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
      (fun p ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε p.1 p.2) Z X) = 0 := by
  have hk0 : k₀ ∈ I := by simpa using hmap 0 h0 X hX
  rw [taylorJetCoeff_twoScaleResidual_1 hIε h0 hI hJX hV1 hu hq hw₂ hw₃ hw₄ hmap hX,
    pdeParamDeriv1_eq_zero hI hk0 hu hV1 hres Z, mul_zero]

/-- Explicit `O(ε²)` Taylor jet before applying `pdeParamDeriv2 = 0`. -/
theorem taylorJetCoeff_twoScaleResidual_2_expand {Iε I JX : Set ℝ} (hIε : IsOpen Iε)
    (h0 : (0 : ℝ) ∈ Iε) (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ : ℝ} {V' V'' V''' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX) {w₂ w₃ w₄ : ℝ → ℝ → ℝ}
    (hw₂ : ContDiffOn ℝ ∞ (Function.uncurry w₂) (Set.univ ×ˢ JX))
    (hw₃ : ContDiffOn ℝ ∞ (Function.uncurry w₃) (Set.univ ×ˢ JX))
    (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {Z X : ℝ} (hX : X ∈ JX) :
    taylorJetCoeff 2 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
      (fun p ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε p.1 p.2) Z X) =
      rescaledLinOp σ k₀ V'' (û k₀) (fun z ↦ w₂ z X) Z - deriv q X * xi3Forcing σ k₀ û Z +
        (1 / 2 : ℝ) * q X ^ 2 * pdeParamDeriv2 σ k₀ V'' V''' û Z := by
  let H : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε p.1 p.2
  obtain ⟨hH, hΩ, hq', hp⟩ :=
    multiscaleAnsatz_jet_setup hJX k₀ hu hq hw₂ hw₃ hw₄ hmap Z hX
  have hk0 : k₀ ∈ I := by simpa using hmap 0 h0 X hX
  have hh_eps : ContDiffOn ℝ ∞ (fun ε ↦ H ε (Z, X)) Iε :=
    hH.comp (contDiffOn_id.prodMk contDiffOn_const) fun ε hε ↦ ⟨hε, Set.mem_univ Z, hX⟩
  have hV1_cd : ContDiff ℝ 1 V' :=
    contDiff_succ_of_hasDerivAt (n := 0) hV1
      (contDiff_zero.2 (continuous_iff_continuousAt.2 fun y ↦ (hV2 y).continuousAt))
  have hV_cd1 : ContDiffAt ℝ 1 (fun ε ↦ V' (H ε (Z, X))) 0 :=
    hV1_cd.contDiffAt.comp 0 ((hh_eps.contDiffAt (hIε.mem_nhds h0)).of_le (by simp))
  have hhd := fun m ↦ hasDerivAt_iteratedDeriv_of_lt
    ((hh_eps.contDiffAt (hIε.mem_nhds h0)).of_le (by simp)) (Nat.lt_succ_self m)
  have hdh : HasDerivAt (fun ε ↦ H ε (Z, X))
      (iteratedDeriv 1 (fun ε ↦ H ε (Z, X)) 0) 0 := by
    simpa only [iteratedDeriv_zero, zero_add] using hhd 0
  have hd2 : HasDerivAt
      (fun ε ↦ V'' (H ε (Z, X)) * iteratedDeriv 1 (fun ε ↦ H ε (Z, X)) ε)
      (V''' (H 0 (Z, X)) * iteratedDeriv 1 (fun ε ↦ H ε (Z, X)) 0 ^ 2 +
        V'' (H 0 (Z, X)) * iteratedDeriv 2 (fun ε ↦ H ε (Z, X)) 0) 0 := by
    have ha := (hV2 (H 0 (Z, X))).comp 0 hdh
    refine (ha.fun_mul (hhd 1)).congr_deriv ?_
    dsimp only [Function.comp_def]; ring
  have hd2' := hd2.congr_of_eventuallyEq
    (eventuallyEq_iteratedDeriv_comp hIε h0 hV1 hV2 hh_eps).1
  have hsplit := taylorJetCoeff_twoScaleResidual_split (σ := σ) (k₀ := k₀) hIε h0 hJX hq hH
    (m := 1) hX hV_cd1 hd2'.differentiableAt
  let c : ℕ → ℝ × ℝ → ℝ := fun j p ↦ taylorJetCoeff j (fun ε ↦ H ε p)
  obtain ⟨hc0, hc1⟩ := taylorJetCoeff_ansatz_eqOn_01 hIε h0 hI hu hmap rfl
  have hc2 : EqOn (c 2) (fun p ↦ (1 / 2 : ℝ) * q p.2 ^ 2 * familyMixedDeriv û 2 0 k₀ p.1 +
      w₂ p.1 p.2) (Set.univ ×ˢ JX) := fun p hp' ↦
    (taylorJetCoeff_ansatz hIε h0 hI hu (q := q) (w₂ := w₂) (w₃ := w₃) (w₄ := w₄)
      (Z := p.1) (X := p.2) (fun ε hε ↦ hmap ε hε p.2 hp'.2)).2.2.1
  have hcd := fun j ↦ contDiffOn_taylorJetCoeff hIε h0 hΩ (H := H) hH j
  have hcd_w2 : ContDiff ℝ ∞ (fun z ↦ w₂ z X) := contDiff_slice_w hw₂ hX
  have hcd_u := fun n m ↦ contDiff_familyMixedDeriv_infty_red hI hk0 hu n m
  have hD1c1 : ∀ z, multiscaleSlowDeriv q (c 1) (z, X) =
      q X ^ 2 * familyMixedDeriv û 1 1 k₀ z + deriv q X * familyMixedDeriv û 1 0 k₀ z := fun z ↦ by
    rw [multiscaleSlowDeriv_congrOn hΩ ⟨Set.mem_univ z, hX⟩ hc1,
      multiscaleSlowDeriv_sep q q (familyMixedDeriv û 1 0 k₀)
        ((hq.contDiffAt (hJX.mem_nhds hX)).differentiableAt (by simp)),
      ← familyMixedDeriv_succ_snd û 1 0 k₀ z]; ring
  have hD12c0 : ∀ z, (multiscaleSlowDeriv q)^[2] (c 0) (z, X) =
      q X ^ 2 * familyMixedDeriv û 0 2 k₀ z + deriv q X * familyMixedDeriv û 0 1 k₀ z := fun z ↦ by
    rw [multiscaleSlowDeriv_iterate_congrOn hΩ 2 hc0 ⟨Set.mem_univ z, hX⟩,
      multiscaleSlowDeriv_iterate_fst_eq hJX 1 ⟨Set.mem_univ z, hX⟩, Function.iterate_one,
      multiscaleSlowDeriv_sep q q (deriv (û k₀))
        ((hq.contDiffAt (hJX.mem_nhds hX)).differentiableAt (by simp)),
      show deriv (û k₀) z =
        familyMixedDeriv û 0 1 k₀ z from (familyMixedDeriv_zero_one û k₀ z).symm,
      show deriv (deriv (û k₀)) z = familyMixedDeriv û 0 2 k₀ z by
        rw [← iteratedDeriv_one (f := û k₀), ← iteratedDeriv_succ, ← familyMixedDeriv_zero_fst]]
    ring
  have hD0m_c2 : ∀ m, (twoScaleD0 k₀)^[m] (c 2) (Z, X) =
      k₀ ^ m * ((1 / 2 : ℝ) * q X ^ 2 * familyMixedDeriv û 2 m k₀ Z +
        iteratedDeriv m (fun z ↦ w₂ z X) Z) := fun m ↦ by
    rw [twoScaleD0_iterate_eq_of_slice ((hcd 2).of_le (by simp)) hX
        (fun z ↦ hc2 ⟨Set.mem_univ z, hX⟩) Z]
    dsimp only
    rw [iteratedDeriv_add_infty (contDiff_const.mul (hcd_u 2 0)) hcd_w2 Z,
      iteratedDeriv_const_mul_field, familyMixedDeriv_iteratedDeriv_snd_red]; simp
  have hD0m_D1c1 : ∀ m, (twoScaleD0 k₀)^[m] (multiscaleSlowDeriv q (c 1)) (Z, X) =
      k₀ ^ m * (q X ^ 2 * familyMixedDeriv û 1 (1 + m) k₀ Z +
        deriv q X * familyMixedDeriv û 1 m k₀ Z) := fun m ↦ by
    rw [twoScaleD0_iterate_eq_of_slice
        (contDiffOn_multiscaleSlowDeriv hΩ (hq'.of_le (by simp)) ((hcd 1).of_le (by simp)) le_rfl)
        hX hD1c1 Z,
      iteratedDeriv_add_cmul (hcd_u 1 1) (hcd_u 1 0) Z,
      familyMixedDeriv_iteratedDeriv_snd_red, familyMixedDeriv_iteratedDeriv_snd_red]; simp
  have hD02_D12c0 : (twoScaleD0 k₀)^[2] ((multiscaleSlowDeriv q)^[2] (c 0)) (Z, X) =
      k₀ ^ 2 * (q X ^ 2 * familyMixedDeriv û 0 4 k₀ Z +
        deriv q X * familyMixedDeriv û 0 3 k₀ Z) := by
    rw [twoScaleD0_iterate_eq_of_slice
        (contDiffOn_multiscaleSlowDeriv_iterate hΩ hq' 2 ((hcd 0).of_le (by simp)) le_rfl)
        hX hD12c0 Z,
      iteratedDeriv_add_cmul (hcd_u 0 2) (hcd_u 0 1) Z,
      familyMixedDeriv_iteratedDeriv_snd_red, familyMixedDeriv_iteratedDeriv_snd_red]
  have hj4 := (taylorJetCoeff_twoScaleDerivOp_four hIε h0 hΩ (k₀ := k₀) hq' (H := H) hH hp).2.2.1
  have hj2 := (taylorJetCoeff_twoScaleDerivOp_two hIε h0 hΩ (k₀ := k₀) hq' (H := H) hH hp).2.2 0
  have hD01 := hD0m_D1c1 1; rw [Function.iterate_one, pow_one] at hD01
  have hH0 : H 0 (Z, X) = û k₀ Z := by
    have h0' : taylorJetCoeff 0 (fun ε ↦ H ε (Z, X)) = û k₀ Z := hc0 hp
    rwa [taylorJetCoeff_zero] at h0'
  have hH1 : taylorJetCoeff 1 (fun ε ↦ H ε (Z, X)) = q X * familyMixedDeriv û 1 0 k₀ Z := hc1 hp
  have hH2 : taylorJetCoeff 2 (fun ε ↦ H ε (Z, X)) =
      (1 / 2 : ℝ) * q X ^ 2 * familyMixedDeriv û 2 0 k₀ Z + w₂ Z X := hc2 hp
  have hV2_jet : taylorJetCoeff 2 (fun ε ↦ V' (H ε (Z, X))) =
      V'' (û k₀ Z) * ((1 / 2 : ℝ) * q X ^ 2 * familyMixedDeriv û 2 0 k₀ Z + w₂ Z X) +
      (1 / 2 : ℝ) * V''' (û k₀ Z) * (q X * familyMixedDeriv û 1 0 k₀ Z) ^ 2 := by
    rw [taylorJetCoeff_apply, iteratedDeriv_succ, hd2'.deriv, hH0]
    simp only [taylorJetCoeff_apply] at hH1 hH2
    rw [← hH1, ← hH2]
    norm_num; ring
  rw [hsplit, hj4, hj2, hV2_jet, hD0m_c2 4, hD0m_c2 2, hD0m_D1c1 3, hD01,
    hD02_D12c0, hD12c0 Z, pdeParamDeriv2_apply, rescaledLinOp_apply, rescaledLinOp_apply,
    xi3Forcing_apply, familyMixedDeriv_iteratedDeriv_snd_red (r := 4),
    familyMixedDeriv_iteratedDeriv_snd_red (r := 2)]
  simp only [Nat.zero_add]; ring

/-- **`O(ε²)` Taylor jet along a solution family of `(3.2)`**: equals
`rescaledLinOp σ k₀ V'' (û k₀) (fun z ↦ w₂ z X) Z - deriv q X * xi3Forcing σ k₀ û Z`. -/
theorem taylorJetCoeff_twoScaleResidual_2 {Iε I JX : Set ℝ} (hIε : IsOpen Iε)
    (h0 : (0 : ℝ) ∈ Iε) (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ : ℝ} {V' V'' V''' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX) {w₂ w₃ w₄ : ℝ → ℝ → ℝ}
    (hw₂ : ContDiffOn ℝ ∞ (Function.uncurry w₂) (Set.univ ×ˢ JX))
    (hw₃ : ContDiffOn ℝ ∞ (Function.uncurry w₃) (Set.univ ×ˢ JX))
    (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {Z X : ℝ} (hX : X ∈ JX) :
    taylorJetCoeff 2 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
      (fun p ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε p.1 p.2) Z X) =
      rescaledLinOp σ k₀ V'' (û k₀) (fun z ↦ w₂ z X) Z - deriv q X * xi3Forcing σ k₀ û Z := by
  have hk0 : k₀ ∈ I := by simpa using hmap 0 h0 X hX
  rw [taylorJetCoeff_twoScaleResidual_2_expand hIε h0 hI hJX hV1 hV2 hu hq hw₂ hw₃ hw₄ hmap hX,
    pdeParamDeriv2_eq_zero hI hk0 hu hV1 hV2 hres Z, mul_zero, add_zero]

/-- **Fredholm solvability of the `O(ε²)` equation**: under simple kernel `ker L(0) = ℝ ∙ û_z`
and `k₀ ≠ 0`, `L(0) w₂X = q_X rhs_{ξ₃}` has a smooth `2π`-periodic solution `w₂X` iff
`q_X A_k(k₀) = 0`. -/
theorem order2_jet_solvable_iff {σ k₀ : ℝ} {V'' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hk : k₀ ∈ I) (hk0 : k₀ ≠ 0) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k₀ z))
    (hker : LinearMap.ker (floquetPencilCoeff σ k₀ Vpp 0) =
      Submodule.span ℝ {periodicDerivOp (smoothPeriodicSlice hk hu hper)})
    (huz : periodicDerivOp (smoothPeriodicSlice hk hu hper) ≠ 0)
    (q : ℝ → ℝ) (X : ℝ) :
    (∃ w₂X : SmoothPeriodic, ∀ z,
      rescaledLinOp σ k₀ V'' (û k₀) w₂X.1 z - deriv q X * xi3Forcing σ k₀ û z = 0) ↔
      deriv q X * actionDeriv1 σ k₀ û = 0 := by
  have hsl := fun n m ↦ contDiff_familyMixedDeriv_infty_red hI hk hu n m
  have hrhs_cd : ContDiff ℝ ∞ (xi3Forcing σ k₀ û) := by
    simp only [xi3Forcing_def]
    exact ((((contDiff_const.mul (hsl 1 3)).add (contDiff_const.mul (hsl 0 3))).add
      (contDiff_const.mul (hsl 1 1))).add (contDiff_const.mul (hsl 0 1))).neg
  have hrhs_per : Function.Periodic (xi3Forcing σ k₀ û) (2 * Real.pi) := fun z ↦ by
    simp only [xi3Forcing_apply, familyMixedDeriv_periodic hI hper 1 3 hk z,
      familyMixedDeriv_periodic hI hper 0 3 hk z, familyMixedDeriv_periodic hI hper 1 1 hk z,
      familyMixedDeriv_periodic hI hper 0 1 hk z]
  let rhsSP : SmoothPeriodic :=
    ⟨fun z ↦ deriv q X * xi3Forcing σ k₀ û z, mem_smoothPeriodic.2
      ⟨contDiff_const.mul hrhs_cd, fun z ↦ by dsimp only; rw [hrhs_per z]⟩⟩
  have hrange : (∃ w₂X : SmoothPeriodic, ∀ z,
      rescaledLinOp σ k₀ V'' (û k₀) w₂X.1 z - deriv q X * xi3Forcing σ k₀ û z = 0) ↔
      rhsSP ∈ LinearMap.range (floquetPencilCoeff σ k₀ Vpp 0) := by
    constructor
    · rintro ⟨w₂X, hw⟩; refine ⟨w₂X, ?_⟩; ext z
      rw [← rescaledLinOp_eq_floquetPencilCoeff hVpp z]; exact sub_eq_zero.mp (hw z)
    · rintro ⟨w₂X, hw⟩; refine ⟨w₂X, fun z ↦ ?_⟩
      have hz := congrArg (fun f : SmoothPeriodic ↦ f.1 z) hw
      rw [← rescaledLinOp_eq_floquetPencilCoeff hVpp z] at hz; exact sub_eq_zero.mpr hz
  have hus : (periodicDerivOp (smoothPeriodicSlice hk hu hper)).1 = deriv (û k₀) :=
    funext fun z ↦ by
      rw [periodicDerivOp_apply, show (smoothPeriodicSlice hk hu hper).1 = û k₀ from
        funext (smoothPeriodicSlice_apply hk hu hper)]
  have hpair : periodicBilinForm (periodicDerivOp (smoothPeriodicSlice hk hu hper)) rhsSP =
      -(deriv q X * actionDeriv1 σ k₀ û) := by
    rw [periodicBilinForm_apply, hus]
    change periodicInnerProd (deriv (û k₀)) (fun z ↦ deriv q X * xi3Forcing σ k₀ û z) = _
    rw [periodicInnerProd_smul_right,
      show xi3Forcing σ k₀ û = fun z ↦ -(-xi3Forcing σ k₀ û z) from funext fun z ↦ by ring,
      periodicInnerProd_neg_right,
      periodicInnerProd_uz_neg_xi3Forcing_eq_actionDeriv1 (N := 5) hI hk (hu.of_le (by simp))
        hper le_rfl]
    ring
  rw [hrange, fredholm_alternative_fourthOrderPeriodic hk0 huz hker rhsSP, hpair, neg_eq_zero]

/-- Explicit `O(ε²)` solution `w₂(Z, X) = deriv q X * ξ₃ Z + c₂ * deriv (û k₀) Z`: when
`L(0) ξ₃ = xi3Forcing`, this solves the `O(ε²)` equation and makes the `O(ε²)` Taylor jet vanish
for every constant `c₂`. -/
theorem order2_jet_solution_of_xi3 {Iε I JX : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ c₂ : ℝ} {V' V'' V''' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX) {ξ₃ : ℝ → ℝ} (hξ₃_cd : ContDiff ℝ ∞ ξ₃)
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃ z = xi3Forcing σ k₀ û z)
    {w₃ w₄ : ℝ → ℝ → ℝ}
    (hw₃ : ContDiffOn ℝ ∞ (Function.uncurry w₃) (Set.univ ×ˢ JX))
    (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {Z X : ℝ} (hX : X ∈ JX) :
    taylorJetCoeff 2 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
      (fun p ↦ multiscaleAnsatz k₀ û q
        (fun z x ↦ deriv q x * ξ₃ z + c₂ * deriv (û k₀) z) w₃ w₄ ε p.1 p.2) Z X) = 0 := by
  have hk0 : k₀ ∈ I := by simpa using hmap 0 h0 X hX
  have hu0 : ContDiff ℝ ∞ (û k₀) := contDiff_slice_fst hk0 hu
  have hduz : ContDiff ℝ ∞ (deriv (û k₀)) := contDiff_deriv_infty_red hu0
  have hw₂ : ContDiffOn ℝ ∞
      (Function.uncurry fun z x ↦ deriv q x * ξ₃ z + c₂ * deriv (û k₀) z) (Set.univ ×ˢ JX) :=
    (contDiffOn_sep (contDiffOn_deriv_open hJX hq) hξ₃_cd).add
      (contDiffOn_const.mul (hduz.contDiffOn.comp contDiffOn_fst fun _ _ ↦ Set.mem_univ _))
  rw [taylorJetCoeff_twoScaleResidual_2 hIε h0 hI hJX hV1 hV2 hu hres hq hw₂ hw₃ hw₄ hmap hX,
    rescaledLinOp_add_red ((contDiff_const.mul hξ₃_cd).of_le (by simp))
      ((contDiff_const.mul hduz).of_le (by simp)) Z,
    rescaledLinOp_const_mul_red, rescaledLinOp_const_mul_red, hξ₃ Z,
    rescaledLinOp_deriv_eq_zero (hu0.of_le (by simp)) hV1 (hres k₀ hk0) Z]
  ring

end OrdersZeroToTwo

/-! ### 3. `O(ε³)` Taylor Jet, Solution, and Solvability Links -/

section OrderThree

/-- Explicit `O(ε³)` Taylor jet expansion upon substituting
`w₂(Z, X) = deriv q X * ξ₃ Z + c₂ * deriv (û k₀) Z`. -/
theorem taylorJetCoeff_twoScaleResidual_3_expand {Iε I JX : Set ℝ} (hIε : IsOpen Iε)
    (h0 : (0 : ℝ) ∈ Iε) (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ c₂ : ℝ}
    {V' V'' V''' V'''' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX) {ξ₃ ξ₃k : ℝ → ℝ} (hξ₃_cd : ContDiff ℝ ∞ ξ₃)
    {w₃ w₄ : ℝ → ℝ → ℝ}
    (hw₃ : ContDiffOn ℝ ∞ (Function.uncurry w₃) (Set.univ ×ˢ JX))
    (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {Z X : ℝ} (hX : X ∈ JX) :
    taylorJetCoeff 3 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
      (fun p ↦ multiscaleAnsatz k₀ û q
        (fun z x ↦ deriv q x * ξ₃ z + c₂ * deriv (û k₀) z) w₃ w₄ ε p.1 p.2) Z X) =
      rescaledLinOp σ k₀ V'' (û k₀) (fun z ↦ w₃ z X) Z +
      q X * deriv q X *
        (xi3DerivResidual σ k₀ V'' V''' û ξ₃ ξ₃k Z - rescaledLinOp σ k₀ V'' (û k₀) ξ₃k Z) -
      iteratedDeriv 2 q X * xi4Forcing σ k₀ û ξ₃ Z -
      c₂ * q X * rescaledLinOp σ k₀ V'' (û k₀) (familyMixedDeriv û 1 1 k₀) Z := by
  have hk0 : k₀ ∈ I := by simpa using hmap 0 h0 X hX
  have hq1 : ContDiffOn ℝ ∞ (deriv q) JX := contDiffOn_deriv_open hJX hq
  have hcd_u := fun n m ↦ contDiff_familyMixedDeriv_infty_red hI hk0 hu n m
  have hu0 : ContDiff ℝ ∞ (û k₀) := contDiff_slice_fst hk0 hu
  have hduz : ContDiff ℝ ∞ (deriv (û k₀)) := contDiff_deriv_infty_red hu0
  let w₂ : ℝ → ℝ → ℝ := fun z x ↦ deriv q x * ξ₃ z + c₂ * deriv (û k₀) z
  have hw₂ : ContDiffOn ℝ ∞ (Function.uncurry w₂) (Set.univ ×ˢ JX) :=
    (contDiffOn_sep hq1 hξ₃_cd).add
      (contDiffOn_const.mul (hduz.contDiffOn.comp contDiffOn_fst fun _ _ ↦ Set.mem_univ _))
  let H : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε p.1 p.2
  obtain ⟨hH, hΩ, hq', hp⟩ :=
    multiscaleAnsatz_jet_setup hJX k₀ hu hq hw₂ hw₃ hw₄ hmap Z hX
  have hh_eps : ContDiffOn ℝ ∞ (fun ε ↦ H ε (Z, X)) Iε :=
    hH.comp (contDiffOn_id.prodMk contDiffOn_const) fun ε hε ↦ ⟨hε, Set.mem_univ Z, hX⟩
  have hV2_cd : ContDiff ℝ 1 V'' :=
    contDiff_succ_of_hasDerivAt (n := 0) hV2
      (contDiff_zero.2 (continuous_iff_continuousAt.2 fun y ↦ (hV3 y).continuousAt))
  have hV1_cd : ContDiff ℝ 2 V' := contDiff_succ_of_hasDerivAt (n := 1) hV1 hV2_cd
  have hV_cd2 : ContDiffAt ℝ 2 (fun ε ↦ V' (H ε (Z, X))) 0 :=
    hV1_cd.contDiffAt.comp 0 ((hh_eps.contDiffAt (hIε.mem_nhds h0)).of_le (by simp))
  have hhd := fun m ↦ hasDerivAt_iteratedDeriv_of_lt
    ((hh_eps.contDiffAt (hIε.mem_nhds h0)).of_le (by simp)) (Nat.lt_succ_self m)
  have hdh : HasDerivAt (fun ε ↦ H ε (Z, X))
      (iteratedDeriv 1 (fun ε ↦ H ε (Z, X)) 0) 0 := by
    simpa only [iteratedDeriv_zero, zero_add] using hhd 0
  have hd3 : HasDerivAt
      (fun ε ↦ V''' (H ε (Z, X)) * iteratedDeriv 1 (fun ε ↦ H ε (Z, X)) ε ^ 2 +
        V'' (H ε (Z, X)) * iteratedDeriv 2 (fun ε ↦ H ε (Z, X)) ε)
      (V'''' (H 0 (Z, X)) * iteratedDeriv 1 (fun ε ↦ H ε (Z, X)) 0 ^ 3 +
        3 * V''' (H 0 (Z, X)) * iteratedDeriv 1 (fun ε ↦ H ε (Z, X)) 0 *
          iteratedDeriv 2 (fun ε ↦ H ε (Z, X)) 0 +
        V'' (H 0 (Z, X)) * iteratedDeriv 3 (fun ε ↦ H ε (Z, X)) 0) 0 := by
    have ha := ((hV3 (H 0 (Z, X))).comp 0 hdh).fun_mul ((hhd 1).fun_pow 2)
    have hb := ((hV2 (H 0 (Z, X))).comp 0 hdh).fun_mul (hhd 2)
    refine (ha.fun_add hb).congr_deriv ?_
    dsimp only [Function.comp_def]; ring
  have hd3' := hd3.congr_of_eventuallyEq
    (eventuallyEq_iteratedDeriv_comp hIε h0 hV1 hV2 hh_eps).2
  have hsplit := taylorJetCoeff_twoScaleResidual_split (σ := σ) (k₀ := k₀) hIε h0 hJX hq hH
    (m := 2) hX hV_cd2 hd3'.differentiableAt
  let c : ℕ → ℝ × ℝ → ℝ := fun j p ↦ taylorJetCoeff j (fun ε ↦ H ε p)
  obtain ⟨hc0, hc1⟩ := taylorJetCoeff_ansatz_eqOn_01 hIε h0 hI hu hmap rfl
  have hc2 : EqOn (c 2) (fun p ↦ ((1 / 2 : ℝ) * q p.2 ^ 2 * familyMixedDeriv û 2 0 k₀ p.1 +
      deriv q p.2 * ξ₃ p.1) + c₂ * familyMixedDeriv û 0 1 k₀ p.1) (Set.univ ×ˢ JX) := fun p hp' ↦ by
    have h := (taylorJetCoeff_ansatz hIε h0 hI hu (q := q) (w₂ := w₂) (w₃ := w₃) (w₄ := w₄)
      (Z := p.1) (X := p.2) (fun ε hε ↦ hmap ε hε p.2 hp'.2)).2.2.1
    dsimp only [c, H, w₂] at h ⊢; rw [h, familyMixedDeriv_zero_one]; ring
  have hc3 : EqOn (c 3) (fun p ↦ (1 / 6 : ℝ) * q p.2 ^ 3 * familyMixedDeriv û 3 0 k₀ p.1 +
      w₃ p.1 p.2) (Set.univ ×ˢ JX) := fun p hp' ↦
    (taylorJetCoeff_ansatz hIε h0 hI hu (q := q) (w₂ := w₂) (w₃ := w₃) (w₄ := w₄)
      (Z := p.1) (X := p.2) (fun ε hε ↦ hmap ε hε p.2 hp'.2)).2.2.2.1
  have hcd := fun j ↦ contDiffOn_taylorJetCoeff hIε h0 hΩ (H := H) hH j
  have hcd_w3 : ContDiff ℝ ∞ (fun z ↦ w₃ z X) := contDiff_slice_w hw₃ hX
  have hcd_ξ₃1 : ContDiff ℝ ∞ (deriv ξ₃) := contDiff_deriv_infty_red hξ₃_cd
  have hdq0 : HasDerivAt q (deriv q X) X :=
    ((hq.contDiffAt (hJX.mem_nhds hX)).differentiableAt (by simp)).hasDerivAt
  have hdq1 : HasDerivAt (deriv q) (iteratedDeriv 2 q X) X := by
    have h := ((hq1.contDiffAt (hJX.mem_nhds hX)).differentiableAt (by simp)).hasDerivAt
    rwa [show deriv (deriv q) X = iteratedDeriv 2 q X by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
  have hdqsq : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * q x ^ 2) (q X * deriv q X) X :=
    ((hdq0.fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hD1c2 : ∀ z, multiscaleSlowDeriv q (c 2) (z, X) =
      (((1 / 2 : ℝ) * q X ^ 3 * familyMixedDeriv û 2 1 k₀ z +
        (q X * deriv q X) * familyMixedDeriv û 2 0 k₀ z) +
      ((q X * deriv q X) * deriv ξ₃ z + iteratedDeriv 2 q X * ξ₃ z)) +
      (c₂ * q X) * familyMixedDeriv û 0 2 k₀ z := fun z ↦ by
    have hcA := contDiffOn_sep
      (((contDiffOn_const (c := (1 / 2 : ℝ))).mul (hq.pow 2)).of_le (by simp))
      ((hcd_u 2 0).of_le (by simp)) (n := (1 : ℕ))
    have hcB := contDiffOn_sep (hq1.of_le (by simp)) (hξ₃_cd.of_le (by simp)) (n := (1 : ℕ))
    have hcC := contDiffOn_sep contDiffOn_const ((hcd_u 0 1).of_le (by simp)) (JX := JX)
      (a := fun _ ↦ c₂) (n := (1 : ℕ))
    rw [multiscaleSlowDeriv_congrOn hΩ ⟨Set.mem_univ z, hX⟩ hc2,
      multiscaleSlowDeriv_add hΩ (hcA.add hcB) hcC ⟨Set.mem_univ z, hX⟩,
      multiscaleSlowDeriv_add hΩ hcA hcB ⟨Set.mem_univ z, hX⟩,
      multiscaleSlowDeriv_sep q (fun x ↦ (1 / 2 : ℝ) * q x ^ 2) (familyMixedDeriv û 2 0 k₀)
        hdqsq.differentiableAt,
      multiscaleSlowDeriv_sep q (deriv q) ξ₃ hdq1.differentiableAt,
      multiscaleSlowDeriv_const_mul, multiscaleSlowDeriv_fst,
      hdqsq.deriv, hdq1.deriv, ← familyMixedDeriv_succ_snd û 2 0 k₀ z,
      ← familyMixedDeriv_succ_snd û 0 1 k₀ z]; ring
  have hD12c1 : ∀ z, (multiscaleSlowDeriv q)^[2] (c 1) (z, X) =
      (q X ^ 3 * familyMixedDeriv û 1 2 k₀ z +
        (3 * q X * deriv q X) * familyMixedDeriv û 1 1 k₀ z) +
      iteratedDeriv 2 q X * familyMixedDeriv û 1 0 k₀ z := fun z ↦ by
    rw [multiscaleSlowDeriv_iterate_congrOn hΩ 2 hc1 ⟨Set.mem_univ z, hX⟩,
      multiscaleSlowDeriv_iterate2_sep hJX hq hq (hcd_u 1 0) hX,
      familyMixedDeriv_iteratedDeriv_snd_red (r := 2), ← familyMixedDeriv_succ_snd û 1 0 k₀ z]
    simp only [Nat.zero_add]; ring
  have hD13c0 : ∀ z, (multiscaleSlowDeriv q)^[3] (c 0) (z, X) =
      (q X ^ 3 * familyMixedDeriv û 0 3 k₀ z +
        (3 * q X * deriv q X) * familyMixedDeriv û 0 2 k₀ z) +
      iteratedDeriv 2 q X * familyMixedDeriv û 0 1 k₀ z := fun z ↦ by
    rw [multiscaleSlowDeriv_iterate_congrOn hΩ 3 hc0 ⟨Set.mem_univ z, hX⟩,
      multiscaleSlowDeriv_iterate_fst_eq hJX 2 ⟨Set.mem_univ z, hX⟩,
      multiscaleSlowDeriv_iterate2_sep hJX hq hq hduz hX,
      show deriv (û k₀) = familyMixedDeriv û 0 1 k₀ from
        funext fun w ↦ (familyMixedDeriv_zero_one û k₀ w).symm,
      familyMixedDeriv_iteratedDeriv_snd_red (r := 2), ← familyMixedDeriv_succ_snd û 0 1 k₀ z]
    ring
  have hD0m_c3 : ∀ m, (twoScaleD0 k₀)^[m] (c 3) (Z, X) =
      k₀ ^ m * ((1 / 6 : ℝ) * q X ^ 3 * familyMixedDeriv û 3 m k₀ Z +
        iteratedDeriv m (fun z ↦ w₃ z X) Z) := fun m ↦ by
    rw [twoScaleD0_iterate_eq_of_slice ((hcd 3).of_le (by simp)) hX
        (fun z ↦ hc3 ⟨Set.mem_univ z, hX⟩) Z]
    dsimp only
    rw [iteratedDeriv_add_infty (contDiff_const.mul (hcd_u 3 0)) hcd_w3 Z,
      iteratedDeriv_const_mul_field, familyMixedDeriv_iteratedDeriv_snd_red]; simp
  have hD0m_D1c2 : ∀ m, (twoScaleD0 k₀)^[m] (multiscaleSlowDeriv q (c 2)) (Z, X) =
      k₀ ^ m * ((((1 / 2 : ℝ) * q X ^ 3 * familyMixedDeriv û 2 (1 + m) k₀ Z +
          (q X * deriv q X) * familyMixedDeriv û 2 m k₀ Z) +
        ((q X * deriv q X) * iteratedDeriv (m + 1) ξ₃ Z +
          iteratedDeriv 2 q X * iteratedDeriv m ξ₃ Z)) +
        (c₂ * q X) * familyMixedDeriv û 0 (2 + m) k₀ Z) := fun m ↦ by
    have cd12 : ContDiff ℝ ∞ (fun z ↦
        (1 / 2 : ℝ) * q X ^ 3 * familyMixedDeriv û 2 1 k₀ z +
          (q X * deriv q X) * familyMixedDeriv û 2 0 k₀ z) :=
      (contDiff_const.mul (hcd_u 2 1)).add (contDiff_const.mul (hcd_u 2 0))
    have cd34 : ContDiff ℝ ∞ (fun z ↦
        (q X * deriv q X) * deriv ξ₃ z + iteratedDeriv 2 q X * ξ₃ z) :=
      (contDiff_const.mul hcd_ξ₃1).add (contDiff_const.mul hξ₃_cd)
    rw [twoScaleD0_iterate_eq_of_slice
        (contDiffOn_multiscaleSlowDeriv hΩ (hq'.of_le (by simp)) ((hcd 2).of_le (by simp)) le_rfl)
        hX hD1c2 Z,
      iteratedDeriv_add_infty (cd12.add cd34) (contDiff_const.mul (hcd_u 0 2)) Z,
      iteratedDeriv_add_infty cd12 cd34 Z,
      iteratedDeriv_add_cmul (hcd_u 2 1) (hcd_u 2 0) Z,
      iteratedDeriv_add_cmul hcd_ξ₃1 hξ₃_cd Z, iteratedDeriv_const_mul_field,
      familyMixedDeriv_iteratedDeriv_snd_red, familyMixedDeriv_iteratedDeriv_snd_red,
      familyMixedDeriv_iteratedDeriv_snd_red, iteratedDeriv_deriv_eq_succ_red]; simp
  have hD02_D12c1 : (twoScaleD0 k₀)^[2] ((multiscaleSlowDeriv q)^[2] (c 1)) (Z, X) =
      k₀ ^ 2 * ((q X ^ 3 * familyMixedDeriv û 1 4 k₀ Z +
        (3 * q X * deriv q X) * familyMixedDeriv û 1 3 k₀ Z) +
        iteratedDeriv 2 q X * familyMixedDeriv û 1 2 k₀ Z) := by
    have cd12 : ContDiff ℝ ∞ (fun z ↦
        q X ^ 3 * familyMixedDeriv û 1 2 k₀ z +
          (3 * q X * deriv q X) * familyMixedDeriv û 1 1 k₀ z) :=
      (contDiff_const.mul (hcd_u 1 2)).add (contDiff_const.mul (hcd_u 1 1))
    rw [twoScaleD0_iterate_eq_of_slice
        (contDiffOn_multiscaleSlowDeriv_iterate hΩ hq' 2 ((hcd 1).of_le (by simp)) le_rfl)
        hX hD12c1 Z,
      iteratedDeriv_add_infty cd12 (contDiff_const.mul (hcd_u 1 0)) Z,
      iteratedDeriv_add_cmul (hcd_u 1 2) (hcd_u 1 1) Z, iteratedDeriv_const_mul_field,
      familyMixedDeriv_iteratedDeriv_snd_red, familyMixedDeriv_iteratedDeriv_snd_red,
      familyMixedDeriv_iteratedDeriv_snd_red]
  have hD01_D13c0 : twoScaleD0 k₀ ((multiscaleSlowDeriv q)^[3] (c 0)) (Z, X) =
      k₀ * ((q X ^ 3 * familyMixedDeriv û 0 4 k₀ Z +
        (3 * q X * deriv q X) * familyMixedDeriv û 0 3 k₀ Z) +
        iteratedDeriv 2 q X * familyMixedDeriv û 0 2 k₀ Z) := by
    have cd12 : ContDiff ℝ ∞ (fun z ↦
        q X ^ 3 * familyMixedDeriv û 0 3 k₀ z +
          (3 * q X * deriv q X) * familyMixedDeriv û 0 2 k₀ z) :=
      (contDiff_const.mul (hcd_u 0 3)).add (contDiff_const.mul (hcd_u 0 2))
    have h := twoScaleD0_iterate_eq_of_slice (k₀ := k₀) (m := 1)
      (contDiffOn_multiscaleSlowDeriv_iterate hΩ hq' 3 ((hcd 0).of_le (by simp)) le_rfl)
      hX hD13c0 Z
    rw [Function.iterate_one, pow_one,
      iteratedDeriv_add_infty cd12 (contDiff_const.mul (hcd_u 0 1)) Z,
      iteratedDeriv_add_cmul (hcd_u 0 3) (hcd_u 0 2) Z, iteratedDeriv_const_mul_field,
      familyMixedDeriv_iteratedDeriv_snd_red, familyMixedDeriv_iteratedDeriv_snd_red,
      familyMixedDeriv_iteratedDeriv_snd_red] at h
    exact h
  have hj4 := (taylorJetCoeff_twoScaleDerivOp_four hIε h0 hΩ (k₀ := k₀) hq' (H := H) hH hp).2.2.2.1
  have hj2 := (taylorJetCoeff_twoScaleDerivOp_two hIε h0 hΩ (k₀ := k₀) hq' (H := H) hH hp).2.2 1
  have hD01 := hD0m_D1c2 1; rw [Function.iterate_one, pow_one, iteratedDeriv_one] at hD01
  have hH0 : H 0 (Z, X) = û k₀ Z := by
    have h0' : taylorJetCoeff 0 (fun ε ↦ H ε (Z, X)) = û k₀ Z := hc0 hp
    rwa [taylorJetCoeff_zero] at h0'
  have hH1 : taylorJetCoeff 1 (fun ε ↦ H ε (Z, X)) = q X * familyMixedDeriv û 1 0 k₀ Z := hc1 hp
  have hH2 : taylorJetCoeff 2 (fun ε ↦ H ε (Z, X)) =
      ((1 / 2 : ℝ) * q X ^ 2 * familyMixedDeriv û 2 0 k₀ Z + deriv q X * ξ₃ Z) +
        c₂ * familyMixedDeriv û 0 1 k₀ Z := hc2 hp
  have hH3 : taylorJetCoeff 3 (fun ε ↦ H ε (Z, X)) =
      (1 / 6 : ℝ) * q X ^ 3 * familyMixedDeriv û 3 0 k₀ Z + w₃ Z X := hc3 hp
  have hV3_jet : taylorJetCoeff 3 (fun ε ↦ V' (H ε (Z, X))) =
      V'' (û k₀ Z) * ((1 / 6 : ℝ) * q X ^ 3 * familyMixedDeriv û 3 0 k₀ Z + w₃ Z X) +
      V''' (û k₀ Z) * (q X * familyMixedDeriv û 1 0 k₀ Z) *
        (((1 / 2 : ℝ) * q X ^ 2 * familyMixedDeriv û 2 0 k₀ Z + deriv q X * ξ₃ Z) +
          c₂ * familyMixedDeriv û 0 1 k₀ Z) +
      (1 / 6 : ℝ) * V'''' (û k₀ Z) * (q X * familyMixedDeriv û 1 0 k₀ Z) ^ 3 := by
    rw [taylorJetCoeff_apply, iteratedDeriv_succ, hd3'.deriv, hH0]
    simp only [taylorJetCoeff_apply] at hH1 hH2 hH3
    rw [← hH1, ← hH2, ← hH3, show (3 : ℕ).factorial = 6 by decide]
    norm_num; ring
  have hp3 := pdeParamDeriv3_eq_zero hI hk0 hu hV1 hV2 hV3 hres Z
  have hp1z := pdeParamDeriv1_derivZ_eq_zero hI hk0 hu hV1 hV2 hres Z
  rw [pdeParamDeriv3_apply, rescaledLinOp_apply,
    familyMixedDeriv_iteratedDeriv_snd_red (r := 4),
    familyMixedDeriv_iteratedDeriv_snd_red (r := 2)] at hp3
  simp only [Nat.zero_add] at hp3
  rw [hsplit, hj4, hj2, hV3_jet, hD0m_c3 4, hD0m_c3 2, hD0m_D1c2 3, hD01,
    hD02_D12c1, hD12c1 Z, hD01_D13c0, xi3DerivResidual_apply, xi3ForcingParamDeriv_apply,
    xi4Forcing_apply, rescaledLinOp_apply]
  linear_combination (1 / 6 : ℝ) * q X ^ 3 * hp3 + c₂ * q X * hp1z

/-- **`O(ε³)` Taylor jet reduction (Appendix B, `L2086`)**: when `xi3DerivResidual = 0` and
`L(0) ξ₄ = xi4Forcing`, the `O(ε³)` jet reduces to
`L(0)(w₃ - q q_X ξ₃k - q_{XX} ξ₄ - c₂ q û_{zk})`. -/
theorem taylorJetCoeff_twoScaleResidual_3 {Iε I JX : Set ℝ} (hIε : IsOpen Iε)
    (h0 : (0 : ℝ) ∈ Iε) (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ c₂ : ℝ}
    {V' V'' V''' V'''' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX)
    {ξ₃ ξ₃k ξ₄ : ℝ → ℝ} (hξ₃_cd : ContDiff ℝ ∞ ξ₃) (hξ₃k_cd : ContDiff ℝ ∞ ξ₃k)
    (hξ₄_cd : ContDiff ℝ ∞ ξ₄)
    (hξ₃k : ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃ ξ₃k z = 0)
    (hξ₄ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₄ z = xi4Forcing σ k₀ û ξ₃ z)
    {w₃ w₄ : ℝ → ℝ → ℝ}
    (hw₃ : ContDiffOn ℝ ∞ (Function.uncurry w₃) (Set.univ ×ˢ JX))
    (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {Z X : ℝ} (hX : X ∈ JX) :
    taylorJetCoeff 3 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
      (fun p ↦ multiscaleAnsatz k₀ û q
        (fun z x ↦ deriv q x * ξ₃ z + c₂ * deriv (û k₀) z) w₃ w₄ ε p.1 p.2) Z X) =
      rescaledLinOp σ k₀ V'' (û k₀) (fun z ↦ w₃ z X - q X * deriv q X * ξ₃k z -
        iteratedDeriv 2 q X * ξ₄ z - c₂ * q X * familyMixedDeriv û 1 1 k₀ z) Z := by
  have hk0 : k₀ ∈ I := by simpa using hmap 0 h0 X hX
  have hcd_w3 : ContDiff ℝ 4 (fun z ↦ w₃ z X) := (contDiff_slice_w hw₃ hX).of_le (by simp)
  have h1 : ContDiff ℝ 4 fun z ↦ q X * deriv q X * ξ₃k z :=
    contDiff_const.mul (hξ₃k_cd.of_le (by simp))
  have h2 : ContDiff ℝ 4 fun z ↦ iteratedDeriv 2 q X * ξ₄ z :=
    contDiff_const.mul (hξ₄_cd.of_le (by simp))
  have h3 : ContDiff ℝ 4 fun z ↦ c₂ * q X * familyMixedDeriv û 1 1 k₀ z :=
    contDiff_const.mul ((contDiff_familyMixedDeriv_infty_red hI hk0 hu 1 1).of_le (by simp))
  rw [taylorJetCoeff_twoScaleResidual_3_expand hIε h0 hI hJX hV1 hV2 hV3 hu hres hq hξ₃_cd
      hw₃ hw₄ hmap hX (ξ₃k := ξ₃k),
    hξ₃k Z, ← hξ₄ Z,
    rescaledLinOp_sub_red ((hcd_w3.sub h1).sub h2) h3 Z,
    rescaledLinOp_sub_red (hcd_w3.sub h1) h2 Z, rescaledLinOp_sub_red hcd_w3 h1 Z,
    rescaledLinOp_const_mul_red, rescaledLinOp_const_mul_red, rescaledLinOp_const_mul_red]
  ring

/-- Explicit `O(ε³)` solution:
`w₃(Z, X) = q q_X ξ₃k + q_{XX} ξ₄ + c₂ q û_{zk} + c₃ û_z` solves the `O(ε³)` jet equation
identically for every pair of constants `c₂, c₃`. -/
theorem order3_jet_solution_of_chain {Iε I JX : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ c₂ c₃ : ℝ} {V' V'' V''' V'''' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX)
    {ξ₃ ξ₃k ξ₄ : ℝ → ℝ} (hξ₃_cd : ContDiff ℝ ∞ ξ₃) (hξ₃k_cd : ContDiff ℝ ∞ ξ₃k)
    (hξ₄_cd : ContDiff ℝ ∞ ξ₄)
    (hξ₃k : ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃ ξ₃k z = 0)
    (hξ₄ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₄ z = xi4Forcing σ k₀ û ξ₃ z)
    {w₄ : ℝ → ℝ → ℝ} (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {Z X : ℝ} (hX : X ∈ JX) :
    taylorJetCoeff 3 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
      (fun p ↦ multiscaleAnsatz k₀ û q
        (fun z x ↦ deriv q x * ξ₃ z + c₂ * deriv (û k₀) z)
        (fun z x ↦ q x * deriv q x * ξ₃k z + iteratedDeriv 2 q x * ξ₄ z +
          c₂ * q x * familyMixedDeriv û 1 1 k₀ z + c₃ * deriv (û k₀) z)
        w₄ ε p.1 p.2) Z X) = 0 := by
  have hk0 : k₀ ∈ I := by simpa using hmap 0 h0 X hX
  have hu0 : ContDiff ℝ ∞ (û k₀) := contDiff_slice_fst hk0 hu
  have hduz : ContDiff ℝ ∞ (deriv (û k₀)) := contDiff_deriv_infty_red hu0
  have hw₃ : ContDiffOn ℝ ∞ (Function.uncurry fun z x ↦ q x * deriv q x * ξ₃k z +
      iteratedDeriv 2 q x * ξ₄ z + c₂ * q x * familyMixedDeriv û 1 1 k₀ z +
      c₃ * deriv (û k₀) z) (Set.univ ×ˢ JX) :=
    (((contDiffOn_sep (hq.mul (contDiffOn_deriv_open hJX hq)) hξ₃k_cd).add
      (contDiffOn_sep (contDiffOn_iteratedDeriv_open hJX hq 2) hξ₄_cd)).add
      (contDiffOn_sep (contDiffOn_const.mul hq)
        (contDiff_familyMixedDeriv_infty_red hI hk0 hu 1 1))).add
      (contDiffOn_const.mul (hduz.contDiffOn.comp contDiffOn_fst fun _ _ ↦ Set.mem_univ _))
  rw [taylorJetCoeff_twoScaleResidual_3 hIε h0 hI hJX hV1 hV2 hV3 hu hres hq hξ₃_cd hξ₃k_cd
      hξ₄_cd hξ₃k hξ₄ hw₃ hw₄ hmap hX,
    show (fun z ↦ q X * deriv q X * ξ₃k z + iteratedDeriv 2 q X * ξ₄ z +
        c₂ * q X * familyMixedDeriv û 1 1 k₀ z + c₃ * deriv (û k₀) z -
        q X * deriv q X * ξ₃k z - iteratedDeriv 2 q X * ξ₄ z -
        c₂ * q X * familyMixedDeriv û 1 1 k₀ z) = fun z ↦ c₃ * deriv (û k₀) z from
      funext fun z ↦ by ring,
    rescaledLinOp_const_mul_red,
    rescaledLinOp_deriv_eq_zero (hu0.of_le (by simp)) hV1 (hres k₀ hk0) Z, mul_zero]

/-- Specialization of `order3_jet_solution_of_chain` to `c₂ = 0` (Appendix B `L2090`):
`w₃(Z, X) = q q_X ξ₃k + q_{XX} ξ₄ + c₃ û_z` solves `O(ε³)` identically. -/
theorem order3_jet_solution_of_chain_zero {Iε I JX : Set ℝ} (hIε : IsOpen Iε) (h0 : (0 : ℝ) ∈ Iε)
    (hI : IsOpen I) (hJX : IsOpen JX) {σ k₀ c₃ : ℝ} {V' V'' V''' V'''' : ℝ → ℝ}
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ∀ y, HasDerivAt V''' (V'''' y) y)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q JX)
    {ξ₃ ξ₃k ξ₄ : ℝ → ℝ} (hξ₃_cd : ContDiff ℝ ∞ ξ₃) (hξ₃k_cd : ContDiff ℝ ∞ ξ₃k)
    (hξ₄_cd : ContDiff ℝ ∞ ξ₄)
    (hξ₃k : ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃ ξ₃k z = 0)
    (hξ₄ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₄ z = xi4Forcing σ k₀ û ξ₃ z)
    {w₄ : ℝ → ℝ → ℝ} (hw₄ : ContDiffOn ℝ ∞ (Function.uncurry w₄) (Set.univ ×ˢ JX))
    (hmap : ∀ ε ∈ Iε, ∀ X ∈ JX, k₀ + ε * q X ∈ I) {Z X : ℝ} (hX : X ∈ JX) :
    taylorJetCoeff 3 (fun ε ↦ twoScaleFourthOrderResidual σ V' k₀ ε q
      (fun p ↦ multiscaleAnsatz k₀ û q
        (fun z x ↦ deriv q x * ξ₃ z)
        (fun z x ↦ q x * deriv q x * ξ₃k z + iteratedDeriv 2 q x * ξ₄ z +
          c₃ * deriv (û k₀) z)
        w₄ ε p.1 p.2) Z X) = 0 := by
  simpa using order3_jet_solution_of_chain (c₂ := 0) hIε h0 hI hJX hV1 hV2 hV3 hu hres hq
    hξ₃_cd hξ₃k_cd hξ₄_cd hξ₃k hξ₄ hw₄ hmap hX

/-- **Automatic `O(ε³)` `ξ₄` solvability**: whenever `L(0) ξ₃ = xi3Forcing`, the forcing
`xi4Forcing σ k₀ û ξ₃.1` is automatically orthogonal to `û_z`, and under simple kernel
`ker L(0) = ℝ ∙ û_z` and `k₀ ≠ 0` there exists `ξ₄ : SmoothPeriodic` with
`L(0) ξ₄ = xi4Forcing`. -/
theorem order3_xi4_exists_of_xi3 {σ k₀ : ℝ} {V' V'' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hk : k₀ ∈ I) (hk0 : k₀ ≠ 0) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y)
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k₀ z))
    (hker : LinearMap.ker (floquetPencilCoeff σ k₀ Vpp 0) =
      Submodule.span ℝ {periodicDerivOp (smoothPeriodicSlice hk hu hper)})
    (huz : periodicDerivOp (smoothPeriodicSlice hk hu hper) ≠ 0)
    {ξ₃ : SmoothPeriodic}
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z) :
    periodicInnerProd (deriv (û k₀)) (xi4Forcing σ k₀ û ξ₃.1) = 0 ∧
    ∃ ξ₄ : SmoothPeriodic, ∀ z,
      rescaledLinOp σ k₀ V'' (û k₀) ξ₄.1 z = xi4Forcing σ k₀ û ξ₃.1 z := by
  let us := smoothPeriodicSlice hk hu hper
  let uk := smoothPeriodicParamDeriv hI hk hu hper
  let ξ₁ := periodicDerivOp us
  have hus : us.1 = û k₀ := funext (smoothPeriodicSlice_apply hk hu hper)
  have hξ₁_fn : ξ₁.1 = deriv (û k₀) := funext fun z ↦ by rw [periodicDerivOp_apply, hus]
  have huk_fn : uk.1 = familyMixedDeriv û 1 0 k₀ := funext fun z ↦ by
    rw [smoothPeriodicParamDeriv_apply, familyMixedDeriv_one_zero]
  have h2 : floquetPencilCoeff σ k₀ Vpp 0 uk = -floquetPencilCoeff σ k₀ Vpp 1 ξ₁ :=
    floquet_paramDeriv_solves_xi2 hI hk hu hV1 hper hres hVpp
  have h3 : floquetPencilCoeff σ k₀ Vpp 0 ξ₃ =
      -floquetPencilCoeff σ k₀ Vpp 1 uk - floquetPencilCoeff σ k₀ Vpp 2 ξ₁ := by
    ext z
    rw [← rescaledLinOp_eq_floquetPencilCoeff hVpp z, hξ₃ z, Submodule.coe_sub,
      Submodule.coe_neg, Pi.sub_apply, Pi.neg_apply, floquetPencilCoeff_one_apply,
      floquetPencilCoeff_two_apply, xi3Forcing_apply]
    have hd1 : deriv uk.1 z = familyMixedDeriv û 1 1 k₀ z := by
      rw [huk_fn, ← familyMixedDeriv_succ_snd û 1 0 k₀ z]
    have hd3 : iteratedDeriv 3 uk.1 z = familyMixedDeriv û 1 3 k₀ z := by
      rw [huk_fn, familyMixedDeriv_iteratedDeriv_snd_red]
    have h01 : ξ₁.1 z = familyMixedDeriv û 0 1 k₀ z := by rw [hξ₁_fn, familyMixedDeriv_zero_one]
    have h03 : iteratedDeriv 2 ξ₁.1 z = familyMixedDeriv û 0 3 k₀ z := by
      rw [hξ₁_fn, iteratedDeriv_deriv_eq_succ_red, ← familyMixedDeriv_zero_fst]
    rw [hd1, hd3, h01, h03]; ring
  have h4rhs : (-floquetPencilCoeff σ k₀ Vpp 1 ξ₃ - floquetPencilCoeff σ k₀ Vpp 2 uk -
      floquetPencilCoeff σ k₀ Vpp 3 ξ₁).1 = xi4Forcing σ k₀ û ξ₃.1 := funext fun z ↦ by
    simp only [Submodule.coe_sub, Submodule.coe_neg, Pi.sub_apply, Pi.neg_apply,
      floquetPencilCoeff_one_apply, floquetPencilCoeff_two_apply, floquetPencilCoeff_three_apply,
      xi4Forcing_apply]
    have h02 : deriv ξ₁.1 z = familyMixedDeriv û 0 2 k₀ z := by
      rw [hξ₁_fn, ← iteratedDeriv_one (f := deriv (û k₀)), iteratedDeriv_deriv_eq_succ_red,
        ← familyMixedDeriv_zero_fst]
    have h12 : iteratedDeriv 2 uk.1 z = familyMixedDeriv û 1 2 k₀ z := by
      rw [huk_fn, familyMixedDeriv_iteratedDeriv_snd_red]
    rw [h02, h12, huk_fn]; ring
  have horth : periodicInnerProd (deriv (û k₀)) (xi4Forcing σ k₀ û ξ₃.1) = 0 := by
    have h := floquet_obstruction_three_pairing_zero h2 h3
    rwa [periodicBilinForm_apply, hξ₁_fn, h4rhs] at h
  obtain ⟨ξ₄, hchain⟩ := floquet_exists_jordanChain_four_of_three hk0 huz hker h2 h3
  have h4eq := (floquet_isPencilJordanChain_four_iff σ k₀ Vpp _).1 hchain |>.2.2.2
  simp only [floquetFourChain_zero, floquetFourChain_one, floquetFourChain_two,
    floquetFourChain_three] at h4eq
  refine ⟨horth, ξ₄, fun z ↦ ?_⟩
  have hz := congrArg (fun f : SmoothPeriodic ↦ f.1 z) h4eq
  rwa [← rescaledLinOp_eq_floquetPencilCoeff hVpp z, h4rhs] at hz

/-- **`O(ε³)` `(ξ₃)_k` solvability link**: the `O(ε³)` `(ξ₃)_k` equation `xi3DerivResidual = 0`
admits a smooth `2π`-periodic solution iff `actionDeriv2 σ k₀ û = 0` (`A_{kk}(k₀) = 0`). -/
theorem order3_xi3k_exists_iff_actionDeriv2_eq_zero {σ k₀ : ℝ} {V' V'' V''' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I) (hk0 : k₀ ≠ 0) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV1 : ∀ y, HasDerivAt V' (V'' y) y) (hV2 : ∀ y, HasDerivAt V'' (V''' y) y)
    (hV3 : ContDiff ℝ ∞ V''')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k₀ z))
    (hker : LinearMap.ker (floquetPencilCoeff σ k₀ Vpp 0) =
      Submodule.span ℝ {periodicDerivOp (smoothPeriodicSlice hk hu hper)})
    (huz : periodicDerivOp (smoothPeriodicSlice hk hu hper) ≠ 0)
    {ξ₃ : SmoothPeriodic}
    (hξ₃ : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z) :
    (∃ ξ₃k : SmoothPeriodic, ∀ z, xi3DerivResidual σ k₀ V'' V''' û ξ₃.1 ξ₃k.1 z = 0) ↔
      actionDeriv2 σ k₀ û = 0 :=
  xi3Deriv_solvable_iff_actionDeriv2_eq_zero hI hk hk0 hu hV1 hV2 hV3 hper hres hVpp hker huz hξ₃

end OrderThree

end Papers.arxiv_2602_05680
