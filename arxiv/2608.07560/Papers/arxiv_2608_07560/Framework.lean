module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Brian Shen, "The Exponent Set: A
   Third Natural Extension of the Mandelbrot-Julia Framework", arXiv:2608.07560,
   https://arxiv.org/abs/2608.07560. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.MandelbrotSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Exponent Set Framework: Principal-Value Powers, Orbits, and Coordinate Fibers

This module formalizes the foundational definitions, branch-cut conventions, maximal complex-power
orbits, coordinate-fiber families, classical quadratic bridges, degenerate pure-power slices, and
higher-dimensional parameter spaces for the three-variable principal-value iteration
$z_{n+1} = z_n^x + c$ ($z_0, c, x \in \mathbb{C}$).

## Main declarations

- `Papers.arxiv_2608_07560.cpowOption`: principal-value complex power $z^x$ returning `none`
  when $z = 0$ and $\mathrm{Re}(x) \le 0$, and `some (z ^ x)` otherwise (with $0^x = 0$ for
  $\mathrm{Re}(x) > 0$).
- `Papers.arxiv_2608_07560.cutDomain`, `Papers.arxiv_2608_07560.cutArg`,
  `Papers.arxiv_2608_07560.cutLog`, `Papers.arxiv_2608_07560.cutCpow`: slit-plane cut domains
  $D_\alpha = \mathbb{C} \setminus \{r e^{i\alpha} : r \ge 0\}$, continuous arguments
  $\mathrm{Arg}_\alpha(z) \in (\alpha - 2\pi, \alpha)$, logarithm branches $\log_{\alpha,k}$, and
  complex power branches $\exp(x \log_{\alpha,k} z)$, together with continuity and principal-branch
  identifications at $\alpha = \pi, k = 0$.
- `Papers.arxiv_2608_07560.orbitOption`, `Papers.arxiv_2608_07560.IsAllTimeDefined`,
  `Papers.arxiv_2608_07560.orbitSeq`, `Papers.arxiv_2608_07560.IsBoundedOrbit`: maximal
  recursive orbits under the zero convention, all-time well-definedness, totalized orbit
  sequences, and orbit boundedness.
- `Papers.arxiv_2608_07560.fullBoundednessLocus`, `Papers.arxiv_2608_07560.mandelbrotFiber`,
  `Papers.arxiv_2608_07560.filledJuliaFiber`, `Papers.arxiv_2608_07560.exponentSet`: the full
  boundedness locus $\mathcal{B} \subset \mathbb{C}^3$ and its three coordinate-fiber families
  $M(z_0, x)$, $J(c, x)$, and the Exponent Set $E(z_0, c)$.
- `Papers.arxiv_2608_07560.mandelbrotFiber_zero_two_eq`,
  `Papers.arxiv_2608_07560.filledJuliaFiber_two_eq`,
  `Papers.arxiv_2608_07560.frontier_filledJuliaFiber_two_eq`: classical $x = 2$ identifications
  with the Mandelbrot set $\mathcal{M}$, filled Julia sets $K(Q_c)$, and Julia sets
  $\mathcal{J}(q_c)$.
- `Papers.arxiv_2608_07560.exponentSet_one_zero`,
  `Papers.arxiv_2608_07560.exponentSet_zero_zero`: exact characterizations of the degenerate
  pure-power slices $E(1, 0) = \mathbb{C}$ and
  $E(0, 0) = \{x \in \mathbb{C} : \mathrm{Re}(x) > 0\}$.
- `Papers.arxiv_2608_07560.realSlice`, `Papers.arxiv_2608_07560.wellDefinedParamSpace`,
  `Papers.arxiv_2608_07560.boundedParamSpace`: two-dimensional real coordinate slices $S_\Phi$,
  the all-time well-definedness locus $\mathcal{W}_{z_0}$, and the boundedness locus
  $\mathcal{P}_{z_0}$ together with their $z_0 = 0$ half-space characterizations.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.1 (`\label{sec:definitions-framework}`, Principal-Value Complex Powers):
  `cpowOption`, `cutDomain`, `cutArg`, `cutLog`, `cutCpow`, and their unfolding, continuity, and
  principal-branch comparison lemmas.
- Section 2.2 (The Three Coordinate-Fiber Families and the Exponent Set) & Section 1:
  `orbitOption`, `IsAllTimeDefined`, `orbitSeq`, `IsBoundedOrbit`, `fullBoundednessLocus`,
  `mandelbrotFiber`, `filledJuliaFiber`, `exponentSet`, `mandelbrotFiber_zero_two_eq`,
  `filledJuliaFiber_two_eq`, and `frontier_filledJuliaFiber_two_eq`.
- Remark 3.3 (Exceptional initial values): `exponentSet_one_zero` and `exponentSet_zero_zero`.
- Section 6.1 (Real-Coordinate Slices): `realSlice`, `realSlice_exponentSet`,
  `realSlice_mandelbrotFiber`, `realSlice_filledJuliaFiber`, and preimage identifications.
- Section 6.3 (Higher-Dimensional Parameter Spaces): `wellDefinedParamSpace`, `boundedParamSpace`,
  fiber identities, `wellDefinedParamSpace_zero_eq`, and `boundedParamSpace_zero_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07560

/-! ### Principal-Value Complex Power with Zero Convention -/

section ComplexPowerOption

/-- Principal-value complex power $z^x$ returning `none` when $z = 0$ and $\mathrm{Re}(x) \le 0$,
and `some (z ^ x)` otherwise (with $0^x = 0$ for $\mathrm{Re}(x) > 0$). -/
noncomputable def cpowOption (z x : ℂ) : Option ℂ :=
  if z = 0 ∧ x.re ≤ 0 then none else some (z ^ x)

/-- Definitional unfolding of `cpowOption`. -/
theorem cpowOption_def (z x : ℂ) :
    cpowOption z x = if z = 0 ∧ x.re ≤ 0 then none else some (z ^ x) := rfl

/-- For every nonzero base $z \ne 0$, `cpowOption z x` equals `some (z ^ x)`. -/
@[simp]
theorem cpowOption_of_ne_zero {z : ℂ} (hz : z ≠ 0) (x : ℂ) :
    cpowOption z x = some (z ^ x) := by
  simp [cpowOption_def, hz]

/-- At $z = 0$ with $\mathrm{Re}(x) > 0$, `cpowOption 0 x` is defined and equals `some 0`. -/
theorem cpowOption_zero_of_re_pos {x : ℂ} (hx : 0 < x.re) :
    cpowOption 0 x = some 0 := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  simp [cpowOption_def, not_le.mpr hx, Complex.zero_cpow hx0]

/-- At $z = 0$ with $\mathrm{Re}(x) \le 0$, `cpowOption 0 x` is undefined (`none`). -/
theorem cpowOption_zero_of_re_nonpos {x : ℂ} (hx : x.re ≤ 0) :
    cpowOption 0 x = none := by
  simp [cpowOption_def, hx]

/-- Characterization of when `cpowOption z x` evaluates to `some w`. -/
@[simp]
theorem cpowOption_eq_some_iff {z x w : ℂ} :
    cpowOption z x = some w ↔ (z ≠ 0 ∨ 0 < x.re) ∧ z ^ x = w := by
  rw [cpowOption_def]
  split_ifs with h
  · have hnot : ¬ (z ≠ 0 ∨ 0 < x.re) := by
      rintro (hz | hx)
      · exact hz h.1
      · exact not_lt_of_ge h.2 hx
    simp [hnot]
  · push Not at h
    have hor : z ≠ 0 ∨ 0 < x.re := by
      by_cases hz : z = 0
      · exact Or.inr (h hz)
      · exact Or.inl hz
    simp [hor]

/-- Characterization of when `cpowOption z x` is defined (`isSome`). -/
@[simp]
theorem cpowOption_isSome_iff {z x : ℂ} :
    (cpowOption z x).isSome ↔ z ≠ 0 ∨ 0 < x.re := by
  rw [Option.isSome_iff_exists]
  refine ⟨fun ⟨w, hw⟩ ↦ (cpowOption_eq_some_iff.mp hw).1, fun h ↦ ⟨z ^ x, ?_⟩⟩
  exact cpowOption_eq_some_iff.mpr ⟨h, rfl⟩

/-- Characterization of when `cpowOption z x` is undefined (`none`). -/
@[simp]
theorem cpowOption_eq_none_iff {z x : ℂ} :
    cpowOption z x = none ↔ z = 0 ∧ x.re ≤ 0 := by
  rw [cpowOption_def]
  split_ifs with h <;> simp [h]

/-- For nonzero $z \ne 0$, `cpowOption z x` agrees with `some (Complex.exp (x * Complex.log z))`. -/
theorem cpowOption_exp_log {z : ℂ} (hz : z ≠ 0) (x : ℂ) :
    cpowOption z x = some (Complex.exp (x * Complex.log z)) := by
  rw [cpowOption_of_ne_zero hz, Complex.cpow_def_of_ne_zero hz, mul_comm]

end ComplexPowerOption

/-! ### Cut Domains and Alternative Logarithm and Power Branches -/

section CutBranches

/-- Slit complex domain $D_\alpha := \mathbb{C} \setminus \{r e^{i\alpha} : r \ge 0\}$
obtained by removing the closed ray at angle $\alpha \in \mathbb{R}$. -/
noncomputable def cutDomain (α : ℝ) : Set ℂ :=
  {z : ℂ | ∀ r : ℝ, 0 ≤ r → z ≠ (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)}

/-- Definitional unfolding of `cutDomain`. -/
theorem cutDomain_def (α : ℝ) :
    cutDomain α =
      {z : ℂ | ∀ r : ℝ, 0 ≤ r → z ≠ (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)} := rfl

/-- Membership characterization for `cutDomain α`. -/
@[simp]
theorem mem_cutDomain_iff {α : ℝ} {z : ℂ} :
    z ∈ cutDomain α ↔ ∀ r : ℝ, 0 ≤ r → z ≠ (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := Iff.rfl

/-- Continuous argument $\mathrm{Arg}_\alpha(z) \in (\alpha - 2\pi, \alpha)$ on the slit domain
$D_\alpha$, obtained by rotating the cut ray to the negative real axis. -/
noncomputable def cutArg (α : ℝ) (z : ℂ) : ℝ :=
  Complex.arg (z * Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I)) + α - Real.pi

/-- Definitional unfolding of `cutArg`. -/
theorem cutArg_def (α : ℝ) (z : ℂ) :
    cutArg α z =
      Complex.arg (z * Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I)) + α - Real.pi := rfl

/-- Branch $\log_{\alpha,k}(z) := \ln\lVert z \rVert + i\mathrm{Arg}_\alpha(z) + 2\pi i k$
of the complex logarithm on $D_\alpha$ for sheet index $k \in \mathbb{Z}$. -/
noncomputable def cutLog (α : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  (Real.log ‖z‖ : ℂ) + (cutArg α z : ℂ) * Complex.I +
    2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)

/-- Definitional unfolding of `cutLog`. -/
theorem cutLog_def (α : ℝ) (k : ℤ) (z : ℂ) :
    cutLog α k z =
      (Real.log ‖z‖ : ℂ) + (cutArg α z : ℂ) * Complex.I +
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := rfl

/-- Complex power $\exp(x \log_{\alpha,k}(z))$ associated with the branch `cutLog α k`. -/
noncomputable def cutCpow (α : ℝ) (k : ℤ) (z x : ℂ) : ℂ :=
  Complex.exp (x * cutLog α k z)

/-- Definitional unfolding of `cutCpow`. -/
theorem cutCpow_def (α : ℝ) (k : ℤ) (z x : ℂ) :
    cutCpow α k z x = Complex.exp (x * cutLog α k z) := rfl

private lemma exp_pi_sub_mul_exp_sub_pi (α : ℝ) :
    Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((α - Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add]
  have hexp : (((Real.pi - α : ℝ) : ℂ) * Complex.I +
      ((α - Real.pi : ℝ) : ℂ) * Complex.I) = 0 := by
    push_cast
    ring
  rw [hexp, Complex.exp_zero]

/-- Every point of `cutDomain α` is nonzero. -/
theorem ne_zero_of_mem_cutDomain {α : ℝ} {z : ℂ} (hz : z ∈ cutDomain α) : z ≠ 0 :=
  fun h0 ↦ hz 0 le_rfl (by simp [h0])

/-- Rotating a point $z \in D_\alpha$ by $e^{i(\pi - \alpha)}$ places it in `Complex.slitPlane`. -/
theorem mul_exp_mem_slitPlane_of_mem_cutDomain {α : ℝ} {z : ℂ} (hz : z ∈ cutDomain α) :
    z * Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  by_contra hnot
  rw [Complex.mem_slitPlane_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨hre, him⟩
  set w : ℂ := z * Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I)
  have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
  have hneg : ((-w.re : ℝ) : ℂ) = -w := by rw [Complex.ofReal_neg, ← hw_real]
  refine hz (-w.re) (neg_nonneg.mpr hre) ?_
  calc
    z = z * (Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((α - Real.pi : ℝ) : ℂ) * Complex.I)) := by
      rw [exp_pi_sub_mul_exp_sub_pi α, mul_one]
    _ = w * Complex.exp (((α - Real.pi : ℝ) : ℂ) * Complex.I) := by rw [mul_assoc]
    _ = (-w) * (-Complex.exp (((α - Real.pi : ℝ) : ℂ) * Complex.I)) := by ring
    _ = ((-w.re : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
      rw [hneg]
      congr 1
      calc
        -Complex.exp (((α - Real.pi : ℝ) : ℂ) * Complex.I)
            = Complex.exp ((Real.pi : ℂ) * Complex.I) *
                Complex.exp (((α - Real.pi : ℝ) : ℂ) * Complex.I) := by
              rw [Complex.exp_pi_mul_I, neg_one_mul]
        _ = Complex.exp ((α : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]
              congr 1
              push_cast
              ring

/-- For $z \in D_\alpha$, the branch argument satisfies
$\mathrm{Arg}_\alpha(z) \in (\alpha - 2\pi, \alpha)$. -/
theorem cutArg_mem_Ioo {α : ℝ} {z : ℂ} (hz : z ∈ cutDomain α) :
    cutArg α z ∈ Set.Ioo (α - 2 * Real.pi) α := by
  have hslit := mul_exp_mem_slitPlane_of_mem_cutDomain hz
  have hne : (z * Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I)).arg ≠ Real.pi :=
    Complex.slitPlane_arg_ne_pi hslit
  have hlt : (z * Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I)).arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) hne
  have hgt : -Real.pi < (z * Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I)).arg :=
    Complex.neg_pi_lt_arg _
  rw [cutArg_def, Set.mem_Ioo]
  constructor <;> linarith

/-- Polar decomposition $\lVert z \rVert e^{i \mathrm{Arg}_\alpha(z)} = z$ for all
$z \in \mathbb{C}$. -/
theorem norm_mul_exp_cutArg (α : ℝ) (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((cutArg α z : ℂ) * Complex.I) = z := by
  set w : ℂ := z * Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I)
  have hnorm : ‖w‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw := Complex.norm_mul_exp_arg_mul_I w
  rw [hnorm] at hw
  have harg : cutArg α z = w.arg + α - Real.pi := rfl
  calc
    (‖z‖ : ℂ) * Complex.exp ((cutArg α z : ℂ) * Complex.I)
        = (‖z‖ : ℂ) * (Complex.exp ((w.arg : ℂ) * Complex.I) *
            Complex.exp (((α - Real.pi : ℝ) : ℂ) * Complex.I)) := by
          rw [harg, ← Complex.exp_add]
          congr 2
          rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sub]
          ring
    _ = ((‖z‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I)) *
          Complex.exp (((α - Real.pi : ℝ) : ℂ) * Complex.I) := by rw [mul_assoc]
    _ = z * (Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((α - Real.pi : ℝ) : ℂ) * Complex.I)) := by rw [hw, mul_assoc]
    _ = z := by rw [exp_pi_sub_mul_exp_sub_pi α, mul_one]

/-- Every branch `cutLog α k` is a right inverse to `Complex.exp` on
$\mathbb{C} \setminus \{0\}$. -/
theorem exp_cutLog {α : ℝ} (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (cutLog α k z) = z := by
  rw [cutLog_def, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.mpr hz)]
  have hk : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨k, by ring⟩
  rw [hk, mul_one, norm_mul_exp_cutArg]

/-- The branch argument `cutArg α` is continuous on `cutDomain α`. -/
theorem continuousOn_cutArg (α : ℝ) : ContinuousOn (cutArg α) (cutDomain α) := by
  have hmul : Continuous (fun z : ℂ ↦ z * Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I)) :=
    continuous_id.mul continuous_const
  have harg : ContinuousOn
      (fun z : ℂ ↦ Complex.arg (z * Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I)))
      (cutDomain α) :=
    Complex.continuousOn_arg.comp hmul.continuousOn fun _ hz ↦
      mul_exp_mem_slitPlane_of_mem_cutDomain hz
  exact (harg.add continuousOn_const).sub continuousOn_const

/-- The logarithm branch `cutLog α k` is continuous on `cutDomain α`. -/
theorem continuousOn_cutLog (α : ℝ) (k : ℤ) : ContinuousOn (cutLog α k) (cutDomain α) := by
  have hlog_norm : ContinuousOn (fun z : ℂ ↦ (Real.log ‖z‖ : ℂ)) (cutDomain α) := by
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    intro z hz
    exact ((Real.continuousAt_log
      (norm_ne_zero_iff.mpr (ne_zero_of_mem_cutDomain hz))).comp
      continuous_norm.continuousAt).continuousWithinAt
  have harg : ContinuousOn (fun z : ℂ ↦ (cutArg α z : ℂ) * Complex.I) (cutDomain α) :=
    (Complex.continuous_ofReal.continuousOn.comp (continuousOn_cutArg α)
      (Set.mapsTo_univ _ _)).mul continuousOn_const
  exact (hlog_norm.add harg).add continuousOn_const

/-- The complex power branch `cutCpow α k · x` is continuous on `cutDomain α`. -/
theorem continuousOn_cutCpow (α : ℝ) (k : ℤ) (x : ℂ) :
    ContinuousOn (fun z : ℂ ↦ cutCpow α k z x) (cutDomain α) :=
  Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (continuousOn_cutLog α k))

/-- At $\alpha = \pi$, `cutDomain Real.pi` coincides with `Complex.slitPlane`. -/
theorem cutDomain_pi_eq_slitPlane : cutDomain Real.pi = Complex.slitPlane := by
  ext z
  constructor
  · intro hz
    simpa [cutArg_def] using mul_exp_mem_slitPlane_of_mem_cutDomain hz
  · intro hz r hr heq
    rw [Complex.exp_pi_mul_I, mul_neg_one, ← Complex.ofReal_neg] at heq
    rw [Complex.mem_slitPlane_iff] at hz
    rcases hz with hre | him
    · rw [heq, Complex.ofReal_re] at hre
      linarith
    · rw [heq, Complex.ofReal_im] at him
      exact him rfl

/-- At $\alpha = \pi$, `cutArg Real.pi` agrees identically with `Complex.arg`. -/
theorem cutArg_pi_eq_arg (z : ℂ) : cutArg Real.pi z = Complex.arg z := by
  simp [cutArg_def]

/-- At $\alpha = \pi$ and $k = 0$, `cutLog Real.pi 0` agrees with the principal logarithm
`Complex.log`. -/
theorem cutLog_pi_zero_eq_log (z : ℂ) : cutLog Real.pi 0 z = Complex.log z := by
  simp [cutLog_def, cutArg_pi_eq_arg, Complex.log]

/-- At $\alpha = \pi$ and $k = 0$, `cutCpow Real.pi 0 z x` agrees with `z ^ x` for $z \ne 0$. -/
theorem cutCpow_pi_zero_eq_cpow {z : ℂ} (hz : z ≠ 0) (x : ℂ) :
    cutCpow Real.pi 0 z x = z ^ x := by
  rw [cutCpow_def, cutLog_pi_zero_eq_log, Complex.cpow_def_of_ne_zero hz, mul_comm]

end CutBranches

/-! ### Maximal Orbits, Boundedness Locus, and Coordinate Fibers -/

section OrbitsAndFibers

/-- Maximal recursive orbit $z_{n+1} = z_n^x + c$ represented as a sequence in `Option ℂ`,
terminating with `none` if an iterate hits $0$ when $\mathrm{Re}(x) \le 0$. -/
noncomputable def orbitOption (z₀ c x : ℂ) : ℕ → Option ℂ
  | 0 => some z₀
  | n + 1 => (orbitOption z₀ c x n).bind fun z ↦ (cpowOption z x).map (· + c)

/-- Initial step of `orbitOption`. -/
@[simp]
theorem orbitOption_zero (z₀ c x : ℂ) : orbitOption z₀ c x 0 = some z₀ := rfl

/-- Recursive step of `orbitOption`. -/
@[simp]
theorem orbitOption_succ (z₀ c x : ℂ) (n : ℕ) :
    orbitOption z₀ c x (n + 1) =
      (orbitOption z₀ c x n).bind fun z ↦ (cpowOption z x).map (· + c) := rfl

private lemma orbitOption_isSome_pred {z₀ c x : ℂ} {k : ℕ}
    (hk : (orbitOption z₀ c x (k + 1)).isSome) : (orbitOption z₀ c x k).isSome := by
  cases ho : orbitOption z₀ c x k with
  | none => simp [orbitOption_succ, ho] at hk
  | some _ => rfl

/-- Well-definedness of the $n$-th iterate implies well-definedness of all earlier iterates. -/
theorem orbitOption_isSome_of_le {z₀ c x : ℂ} {m n : ℕ} (hmn : m ≤ n)
    (hn : (orbitOption z₀ c x n).isSome) : (orbitOption z₀ c x m).isSome := by
  induction hmn with
  | refl => exact hn
  | @step k _ ih => exact ih (orbitOption_isSome_pred hn)

/-- Predicate asserting that the orbit of $(z_0, c, x)$ is defined for every $n \ge 0$. -/
def IsAllTimeDefined (z₀ c x : ℂ) : Prop :=
  ∀ n : ℕ, (orbitOption z₀ c x n).isSome

/-- Definitional unfolding of `IsAllTimeDefined`. -/
theorem isAllTimeDefined_def (z₀ c x : ℂ) :
    IsAllTimeDefined z₀ c x = ∀ n : ℕ, (orbitOption z₀ c x n).isSome := rfl

/-- Characterization of `IsAllTimeDefined`. -/
@[simp]
theorem isAllTimeDefined_iff {z₀ c x : ℂ} :
    IsAllTimeDefined z₀ c x ↔ ∀ n : ℕ, (orbitOption z₀ c x n).isSome := Iff.rfl

/-- Totalized complex-valued orbit sequence
$z_n := (\mathrm{orbitOption}\ z_0\ c\ x\ n).\mathrm{getD}\ 0$. -/
noncomputable def orbitSeq (z₀ c x : ℂ) (n : ℕ) : ℂ :=
  (orbitOption z₀ c x n).getD 0

/-- Definitional unfolding of `orbitSeq`. -/
theorem orbitSeq_def (z₀ c x : ℂ) (n : ℕ) :
    orbitSeq z₀ c x n = (orbitOption z₀ c x n).getD 0 := rfl

/-- Initial value $z_0$ of `orbitSeq`. -/
@[simp]
theorem orbitSeq_zero (z₀ c x : ℂ) : orbitSeq z₀ c x 0 = z₀ := rfl

/-- When the orbit is all-time defined, `orbitOption z₀ c x n = some (orbitSeq z₀ c x n)`. -/
theorem orbitOption_eq_some_orbitSeq {z₀ c x : ℂ} (h : IsAllTimeDefined z₀ c x) (n : ℕ) :
    orbitOption z₀ c x n = some (orbitSeq z₀ c x n) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h n)
  simp [orbitSeq_def, hw]

/-- Along an all-time defined orbit, `orbitSeq` satisfies $z_{n+1} = z_n^x + c$. -/
theorem orbitSeq_succ_of_isAllTimeDefined {z₀ c x : ℂ} (h : IsAllTimeDefined z₀ c x) (n : ℕ) :
    orbitSeq z₀ c x (n + 1) = (orbitSeq z₀ c x n) ^ x + c := by
  have hn := orbitOption_eq_some_orbitSeq h n
  have hn1 := orbitOption_eq_some_orbitSeq h (n + 1)
  rw [orbitOption_succ, hn, Option.bind_some] at hn1
  have hsome : (cpowOption (orbitSeq z₀ c x n) x).isSome := by
    cases hc : cpowOption (orbitSeq z₀ c x n) x with
    | none => simp [hc] at hn1
    | some _ => rfl
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
  have hw_eq := (cpowOption_eq_some_iff.mp hw).2
  rw [hw, Option.map_some, Option.some.injEq] at hn1
  rw [← hn1, hw_eq]

/-- If the $n$-th iterate is nonzero, then $z_{n+1} = z_n^x + c$ holds unconditionally. -/
theorem orbitSeq_succ_of_ne_zero {z₀ c x : ℂ} {n : ℕ} (hn : orbitSeq z₀ c x n ≠ 0) :
    orbitSeq z₀ c x (n + 1) = (orbitSeq z₀ c x n) ^ x + c := by
  cases ho : orbitOption z₀ c x n with
  | none => simp [orbitSeq_def, ho] at hn
  | some z =>
    have hz : z ≠ 0 := by simpa [orbitSeq_def, ho] using hn
    simp [orbitSeq_def, orbitOption_succ, ho, cpowOption_of_ne_zero hz]

/-- Any sequence $z : \mathbb{N} \to \mathbb{C}$ satisfying $z_0 = z_0$, $z_{n+1} = z_n^x + c$, and
$z_n \ne 0$ for all $n$ witnesses all-time well-definedness and agrees with `orbitSeq`. -/
theorem isAllTimeDefined_of_forall_ne_zero {z₀ c x : ℂ} (z : ℕ → ℂ) (hz0 : z 0 = z₀)
    (hstep : ∀ n : ℕ, z (n + 1) = z n ^ x + c) (hne : ∀ n : ℕ, z n ≠ 0) :
    IsAllTimeDefined z₀ c x ∧ ∀ n : ℕ, orbitSeq z₀ c x n = z n := by
  have hopt : ∀ n : ℕ, orbitOption z₀ c x n = some (z n) := by
    intro n
    induction n with
    | zero => simp [orbitOption_zero, hz0]
    | succ n ih =>
      simp [orbitOption_succ, ih, cpowOption_of_ne_zero (hne n), hstep n]
  exact ⟨fun n ↦ by simp [hopt n], fun n ↦ by simp [orbitSeq_def, hopt n]⟩

/-- Whenever $\mathrm{Re}(x) > 0$, every orbit is defined for all time. -/
theorem isAllTimeDefined_of_re_pos {z₀ c x : ℂ} (hx : 0 < x.re) :
    IsAllTimeDefined z₀ c x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ih
    have hsome : (cpowOption z x).isSome := cpowOption_isSome_iff.mpr (Or.inr hx)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    simp [orbitOption_succ, hz, hw]

/-- Boundedness of the orbit norm sequence $\sup_{n \ge 0} \lVert z_n \rVert < \infty$. -/
def IsBoundedOrbit (z₀ c x : ℂ) : Prop :=
  BddAbove (Set.range fun n : ℕ ↦ ‖orbitSeq z₀ c x n‖)

/-- Definitional unfolding of `IsBoundedOrbit`. -/
theorem isBoundedOrbit_def (z₀ c x : ℂ) :
    IsBoundedOrbit z₀ c x = BddAbove (Set.range fun n : ℕ ↦ ‖orbitSeq z₀ c x n‖) := rfl

/-- Explicit upper-bound characterization of `IsBoundedOrbit`. -/
theorem isBoundedOrbit_iff_exists_le {z₀ c x : ℂ} :
    IsBoundedOrbit z₀ c x ↔ ∃ B : ℝ, ∀ n : ℕ, ‖orbitSeq z₀ c x n‖ ≤ B := by
  rw [isBoundedOrbit_def, BddAbove, upperBounds, Set.nonempty_def]
  simp only [Set.mem_ofPred_eq, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Equivalence between `IsBoundedOrbit` and `Bornology.IsBounded` of the orbit range
in $\mathbb{C}$. -/
theorem isBoundedOrbit_iff_isBounded {z₀ c x : ℂ} :
    IsBoundedOrbit z₀ c x ↔ Bornology.IsBounded (Set.range fun n : ℕ ↦ orbitSeq z₀ c x n) := by
  rw [isBoundedOrbit_iff_exists_le, Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  simp [Set.subset_def, Metric.mem_closedBall, dist_zero_right]

/-- Full boundedness locus $\mathcal{B} \subset \mathbb{C}^3$ of triples $(z_0, c, x)$ whose
forward orbit is all-time defined and bounded. -/
def fullBoundednessLocus : Set (ℂ × ℂ × ℂ) :=
  {p : ℂ × ℂ × ℂ | IsAllTimeDefined p.1 p.2.1 p.2.2 ∧ IsBoundedOrbit p.1 p.2.1 p.2.2}

/-- Definitional unfolding of `fullBoundednessLocus`. -/
theorem fullBoundednessLocus_def :
    fullBoundednessLocus =
      {p : ℂ × ℂ × ℂ | IsAllTimeDefined p.1 p.2.1 p.2.2 ∧ IsBoundedOrbit p.1 p.2.1 p.2.2} := rfl

/-- Membership characterization for `fullBoundednessLocus`. -/
@[simp]
theorem mem_fullBoundednessLocus_iff {p : ℂ × ℂ × ℂ} :
    p ∈ fullBoundednessLocus ↔ IsAllTimeDefined p.1 p.2.1 p.2.2 ∧ IsBoundedOrbit p.1 p.2.1 p.2.2 :=
  Iff.rfl

/-- Mandelbrot-type $c$-plane coordinate fiber
$M(z_0, x) := \{c \in \mathbb{C} : (z_0, c, x) \in \mathcal{B}\}$. -/
def mandelbrotFiber (z₀ x : ℂ) : Set ℂ :=
  {c : ℂ | (z₀, c, x) ∈ fullBoundednessLocus}

/-- Definitional unfolding of `mandelbrotFiber`. -/
theorem mandelbrotFiber_def (z₀ x : ℂ) :
    mandelbrotFiber z₀ x = {c : ℂ | (z₀, c, x) ∈ fullBoundednessLocus} := rfl

/-- Membership characterization for `mandelbrotFiber`. -/
@[simp]
theorem mem_mandelbrotFiber_iff {z₀ x c : ℂ} :
    c ∈ mandelbrotFiber z₀ x ↔ IsAllTimeDefined z₀ c x ∧ IsBoundedOrbit z₀ c x := Iff.rfl

/-- Filled Julia-type $z_0$-plane coordinate fiber
$J(c, x) := \{z_0 \in \mathbb{C} : (z_0, c, x) \in \mathcal{B}\}$. -/
def filledJuliaFiber (c x : ℂ) : Set ℂ :=
  {z₀ : ℂ | (z₀, c, x) ∈ fullBoundednessLocus}

/-- Definitional unfolding of `filledJuliaFiber`. -/
theorem filledJuliaFiber_def (c x : ℂ) :
    filledJuliaFiber c x = {z₀ : ℂ | (z₀, c, x) ∈ fullBoundednessLocus} := rfl

/-- Membership characterization for `filledJuliaFiber`. -/
@[simp]
theorem mem_filledJuliaFiber_iff {c x z₀ : ℂ} :
    z₀ ∈ filledJuliaFiber c x ↔ IsAllTimeDefined z₀ c x ∧ IsBoundedOrbit z₀ c x := Iff.rfl

/-- The Exponent Set (E-Set) $E(z_0, c) := \{x \in \mathbb{C} : (z_0, c, x) \in \mathcal{B}\}$. -/
def exponentSet (z₀ c : ℂ) : Set ℂ :=
  {x : ℂ | (z₀, c, x) ∈ fullBoundednessLocus}

/-- Definitional unfolding of `exponentSet`. -/
theorem exponentSet_def (z₀ c : ℂ) :
    exponentSet z₀ c = {x : ℂ | (z₀, c, x) ∈ fullBoundednessLocus} := rfl

/-- Membership characterization for `exponentSet`. -/
@[simp]
theorem mem_exponentSet_iff {z₀ c x : ℂ} :
    x ∈ exponentSet z₀ c ↔ IsAllTimeDefined z₀ c x ∧ IsBoundedOrbit z₀ c x := Iff.rfl

end OrbitsAndFibers

/-! ### Classical Quadratic Bridges ($x = 2$) and Degenerate Pure-Power Slices -/

section BridgesAndDegenerateSlices

private lemma orbitSeq_two_eq_iterate (z₀ c : ℂ) (n : ℕ) :
    orbitSeq z₀ c 2 n = (Complex.quadraticMap c)^[n] z₀ := by
  have hdef : IsAllTimeDefined z₀ c 2 := isAllTimeDefined_of_re_pos (by norm_num)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbitSeq_succ_of_isAllTimeDefined hdef n, ih, Complex.cpow_two,
      Function.iterate_succ_apply', Complex.quadraticMap_def]

/-- For $x = 2$, $J(c, 2)$ coincides with the classical filled Julia set $K(Q_c)$. -/
theorem filledJuliaFiber_two_eq (c : ℂ) :
    filledJuliaFiber c 2 = (Complex.quadraticPoly c).filledJuliaSet := by
  ext z₀
  have hdef : IsAllTimeDefined z₀ c 2 := isAllTimeDefined_of_re_pos (by norm_num)
  rw [mem_filledJuliaFiber_iff, Polynomial.mem_filledJuliaSet_iff,
    Complex.eval_quadraticPoly_eq_quadraticMap]
  have hseq : (fun n : ℕ ↦ orbitSeq z₀ c 2 n) = (fun n : ℕ ↦ (Complex.quadraticMap c)^[n] z₀) :=
    funext (orbitSeq_two_eq_iterate z₀ c)
  rw [← hseq, ← isBoundedOrbit_iff_isBounded]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hdef, h⟩⟩

/-- For $x = 2$, $M(0, 2)$ coincides with the classical Mandelbrot set $\mathcal{M}$. -/
theorem mandelbrotFiber_zero_two_eq : mandelbrotFiber 0 2 = Complex.mandelbrotSet := by
  ext c
  rw [Complex.mem_mandelbrotSet_iff, ← filledJuliaFiber_two_eq c,
    mem_mandelbrotFiber_iff, mem_filledJuliaFiber_iff]

/-- For $x = 2$, $\partial J(c, 2)$ coincides with the classical Julia set $\mathcal{J}(q_c)$. -/
theorem frontier_filledJuliaFiber_two_eq (c : ℂ) :
    frontier (filledJuliaFiber c 2) = Dynamics.juliaSet (Complex.quadraticMap c) := by
  rw [filledJuliaFiber_two_eq c, ← Complex.eval_quadraticPoly_eq_quadraticMap c,
    Polynomial.juliaSet_eval_eq_frontier_filledJuliaSet (by simp)]

/-- For the degenerate pure-power pair $(z_0, c) = (1, 0)$, the Exponent Set is all of
$\mathbb{C}$. -/
theorem exponentSet_one_zero : exponentSet 1 0 = Set.univ := by
  ext x
  simp only [mem_exponentSet_iff, Set.mem_univ, iff_true]
  obtain ⟨hdef, hseq⟩ := isAllTimeDefined_of_forall_ne_zero (z₀ := 1) (c := 0) (x := x)
    (fun _ ↦ 1) rfl (fun _ ↦ by simp) (fun _ ↦ one_ne_zero)
  refine ⟨hdef, isBoundedOrbit_iff_exists_le.mpr ⟨1, fun n ↦ ?_⟩⟩
  simp [hseq n]

/-- For the degenerate pure-power pair $(z_0, c) = (0, 0)$, the Exponent Set is the open
right half-plane $\{x \in \mathbb{C} : \mathrm{Re}(x) > 0\}$. -/
theorem exponentSet_zero_zero : exponentSet 0 0 = {x : ℂ | 0 < x.re} := by
  ext x
  simp only [mem_exponentSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hdef, _⟩
    by_contra hle
    push Not at hle
    have h1 := hdef 1
    simp [orbitOption_succ, cpowOption_zero_of_re_nonpos hle] at h1
  · intro hx
    have hdef : IsAllTimeDefined 0 0 x := isAllTimeDefined_of_re_pos hx
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
    have hseq : ∀ n : ℕ, orbitSeq 0 0 x n = 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [orbitSeq_succ_of_isAllTimeDefined hdef n, ih, Complex.zero_cpow hx0, add_zero]
    refine ⟨hdef, isBoundedOrbit_iff_exists_le.mpr ⟨0, fun n ↦ ?_⟩⟩
    simp [hseq n]

end BridgesAndDegenerateSlices

/-! ### Real-Coordinate Slices and Higher-Dimensional Parameter Spaces -/

section ParameterSpaces

/-- Real two-dimensional slice $S_\Phi := \{u \in \mathbb{R}^2 : \Phi(u) \in \mathcal{B}\}$
associated with a map $\Phi : \mathbb{R} \times \mathbb{R} \to \mathbb{C}^3$. -/
def realSlice (Φ : ℝ × ℝ → ℂ × ℂ × ℂ) : Set (ℝ × ℝ) :=
  {u : ℝ × ℝ | Φ u ∈ fullBoundednessLocus}

/-- Definitional unfolding of `realSlice`. -/
theorem realSlice_def (Φ : ℝ × ℝ → ℂ × ℂ × ℂ) :
    realSlice Φ = {u : ℝ × ℝ | Φ u ∈ fullBoundednessLocus} := rfl

/-- Membership characterization for `realSlice`. -/
@[simp]
theorem mem_realSlice_iff {Φ : ℝ × ℝ → ℂ × ℂ × ℂ} {u : ℝ × ℝ} :
    u ∈ realSlice Φ ↔ Φ u ∈ fullBoundednessLocus := Iff.rfl

private lemma realSlice_comp_equivRealProd_symm (f : ℂ → ℂ × ℂ × ℂ) :
    realSlice (fun u : ℝ × ℝ ↦ f (Complex.equivRealProd.symm u)) =
      Complex.equivRealProd '' {z : ℂ | f z ∈ fullBoundednessLocus} := by
  ext u
  refine ⟨fun hu ↦
    ⟨Complex.equivRealProd.symm u, hu, Complex.equivRealProd.apply_symm_apply u⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  simpa [realSlice_def] using hz

/-- Varying the real and imaginary parts of $x$ identifies `realSlice` with `exponentSet z₀ c`. -/
theorem realSlice_exponentSet (z₀ c : ℂ) :
    realSlice (fun u : ℝ × ℝ ↦ (z₀, c, Complex.equivRealProd.symm u)) =
      Complex.equivRealProd '' exponentSet z₀ c :=
  realSlice_comp_equivRealProd_symm (fun x ↦ (z₀, c, x))

/-- Varying the real and imaginary parts of $c$ identifies `realSlice` with
`mandelbrotFiber z₀ x`. -/
theorem realSlice_mandelbrotFiber (z₀ x : ℂ) :
    realSlice (fun u : ℝ × ℝ ↦ (z₀, Complex.equivRealProd.symm u, x)) =
      Complex.equivRealProd '' mandelbrotFiber z₀ x :=
  realSlice_comp_equivRealProd_symm (fun c ↦ (z₀, c, x))

/-- Varying the real and imaginary parts of $z_0$ identifies `realSlice` with
`filledJuliaFiber c x`. -/
theorem realSlice_filledJuliaFiber (c x : ℂ) :
    realSlice (fun u : ℝ × ℝ ↦ (Complex.equivRealProd.symm u, c, x)) =
      Complex.equivRealProd '' filledJuliaFiber c x :=
  realSlice_comp_equivRealProd_symm (fun z₀ ↦ (z₀, c, x))

/-- Preimage identification of the $x$-coordinate slice with `exponentSet z₀ c`. -/
theorem preimage_equivRealProd_realSlice_exponentSet (z₀ c : ℂ) :
    Complex.equivRealProd ⁻¹'
      realSlice (fun u : ℝ × ℝ ↦ (z₀, c, Complex.equivRealProd.symm u)) =
        exponentSet z₀ c := by
  rw [realSlice_exponentSet, Set.preimage_image_eq _ Complex.equivRealProd.injective]

/-- Preimage identification of the $c$-coordinate slice with `mandelbrotFiber z₀ x`. -/
theorem preimage_equivRealProd_realSlice_mandelbrotFiber (z₀ x : ℂ) :
    Complex.equivRealProd ⁻¹'
      realSlice (fun u : ℝ × ℝ ↦ (z₀, Complex.equivRealProd.symm u, x)) =
        mandelbrotFiber z₀ x := by
  rw [realSlice_mandelbrotFiber, Set.preimage_image_eq _ Complex.equivRealProd.injective]

/-- Preimage identification of the $z_0$-coordinate slice with `filledJuliaFiber c x`. -/
theorem preimage_equivRealProd_realSlice_filledJuliaFiber (c x : ℂ) :
    Complex.equivRealProd ⁻¹'
      realSlice (fun u : ℝ × ℝ ↦ (Complex.equivRealProd.symm u, c, x)) =
        filledJuliaFiber c x := by
  rw [realSlice_filledJuliaFiber, Set.preimage_image_eq _ Complex.equivRealProd.injective]

/-- Congruence of `realSlice` under pointwise equality of embeddings. -/
theorem realSlice_congr {Φ Ψ : ℝ × ℝ → ℂ × ℂ × ℂ} (h : ∀ u, Φ u = Ψ u) :
    realSlice Φ = realSlice Ψ := by
  ext u
  simp [realSlice_def, h u]

/-- Varying $x = u_1 + i u_2$ identifies `realSlice` with `exponentSet z₀ c`. -/
theorem realSlice_add_mul_I_exponentSet (z₀ c : ℂ) :
    realSlice (fun u : ℝ × ℝ ↦ (z₀, c, (u.1 : ℂ) + (u.2 : ℂ) * Complex.I)) =
      Complex.equivRealProd '' exponentSet z₀ c := by
  rw [← realSlice_exponentSet z₀ c]
  exact realSlice_congr fun u ↦ by simp [Complex.equivRealProd_symm_apply]

/-- Varying $c = u_1 + i u_2$ identifies `realSlice` with `mandelbrotFiber z₀ x`. -/
theorem realSlice_add_mul_I_mandelbrotFiber (z₀ x : ℂ) :
    realSlice (fun u : ℝ × ℝ ↦ (z₀, (u.1 : ℂ) + (u.2 : ℂ) * Complex.I, x)) =
      Complex.equivRealProd '' mandelbrotFiber z₀ x := by
  rw [← realSlice_mandelbrotFiber z₀ x]
  exact realSlice_congr fun u ↦ by simp [Complex.equivRealProd_symm_apply]

/-- Varying $z_0 = u_1 + i u_2$ identifies `realSlice` with `filledJuliaFiber c x`. -/
theorem realSlice_add_mul_I_filledJuliaFiber (c x : ℂ) :
    realSlice (fun u : ℝ × ℝ ↦ ((u.1 : ℂ) + (u.2 : ℂ) * Complex.I, c, x)) =
      Complex.equivRealProd '' filledJuliaFiber c x := by
  rw [← realSlice_filledJuliaFiber c x]
  exact realSlice_congr fun u ↦ by simp [Complex.equivRealProd_symm_apply]

/-- All-time well-definedness locus $\mathcal{W}_{z_0} := \{(c, x) \in \mathbb{C}^2 :
\text{the orbit of } (z_0, c, x) \text{ is defined for every } n \ge 0\}$. -/
def wellDefinedParamSpace (z₀ : ℂ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | IsAllTimeDefined z₀ p.1 p.2}

/-- Definitional unfolding of `wellDefinedParamSpace`. -/
theorem wellDefinedParamSpace_def (z₀ : ℂ) :
    wellDefinedParamSpace z₀ = {p : ℂ × ℂ | IsAllTimeDefined z₀ p.1 p.2} := rfl

/-- Membership characterization for `wellDefinedParamSpace`. -/
@[simp]
theorem mem_wellDefinedParamSpace_iff {z₀ : ℂ} {p : ℂ × ℂ} :
    p ∈ wellDefinedParamSpace z₀ ↔ IsAllTimeDefined z₀ p.1 p.2 := Iff.rfl

/-- Parameter-space boundedness locus $\mathcal{P}_{z_0} := \{(c, x) \in \mathcal{W}_{z_0} :
\sup_{n \ge 0} \lVert z_n \rVert < +\infty\}$. -/
def boundedParamSpace (z₀ : ℂ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | p ∈ wellDefinedParamSpace z₀ ∧ IsBoundedOrbit z₀ p.1 p.2}

/-- Definitional unfolding of `boundedParamSpace`. -/
theorem boundedParamSpace_def (z₀ : ℂ) :
    boundedParamSpace z₀ =
      {p : ℂ × ℂ | p ∈ wellDefinedParamSpace z₀ ∧ IsBoundedOrbit z₀ p.1 p.2} := rfl

/-- Membership characterization for `boundedParamSpace`. -/
@[simp]
theorem mem_boundedParamSpace_iff {z₀ : ℂ} {p : ℂ × ℂ} :
    p ∈ boundedParamSpace z₀ ↔ IsAllTimeDefined z₀ p.1 p.2 ∧ IsBoundedOrbit z₀ p.1 p.2 :=
  Iff.rfl

/-- The boundedness locus $\mathcal{P}_{z_0}$ is contained in $\mathcal{W}_{z_0}$. -/
theorem boundedParamSpace_subset_wellDefinedParamSpace (z₀ : ℂ) :
    boundedParamSpace z₀ ⊆ wellDefinedParamSpace z₀ :=
  fun _ h ↦ h.1

/-- For fixed $c \in \mathbb{C}$, the $x$-fiber of $\mathcal{P}_{z_0}$ is $E(z_0, c)$. -/
theorem xFiber_boundedParamSpace (z₀ c : ℂ) :
    {x : ℂ | (c, x) ∈ boundedParamSpace z₀} = exponentSet z₀ c := rfl

/-- For fixed $x \in \mathbb{C}$, the $c$-fiber of $\mathcal{P}_{z_0}$ is $M(z_0, x)$. -/
theorem cFiber_boundedParamSpace (z₀ x : ℂ) :
    {c : ℂ | (c, x) ∈ boundedParamSpace z₀} = mandelbrotFiber z₀ x := rfl

/-- At $z_0 = 0$, $\mathcal{W}_0 = \{(c, x) \in \mathbb{C}^2 : \mathrm{Re}(x) > 0\}$. -/
theorem wellDefinedParamSpace_zero_eq :
    wellDefinedParamSpace 0 = {p : ℂ × ℂ | 0 < p.2.re} := by
  ext ⟨c, x⟩
  simp only [mem_wellDefinedParamSpace_iff, Set.mem_ofPred_eq]
  constructor
  · intro hdef
    by_contra hle
    push Not at hle
    have h1 := hdef 1
    simp [orbitOption_succ, cpowOption_zero_of_re_nonpos hle] at h1
  · exact isAllTimeDefined_of_re_pos

/-- At $z_0 = 0$, $\mathcal{P}_0 = \{(c, x) \in \mathbb{C}^2 : \mathrm{Re}(x) > 0
\text{ and the orbit is bounded}\}$. -/
theorem boundedParamSpace_zero_eq :
    boundedParamSpace 0 = {p : ℂ × ℂ | 0 < p.2.re ∧ IsBoundedOrbit 0 p.1 p.2} := by
  ext ⟨c, x⟩
  simp only [mem_boundedParamSpace_iff, Set.mem_ofPred_eq]
  have hiff : IsAllTimeDefined 0 c x ↔ 0 < x.re := by
    simpa using (Set.ext_iff.mp wellDefinedParamSpace_zero_eq (c, x))
  rw [hiff]

end ParameterSpaces

end Papers.arxiv_2608_07560
