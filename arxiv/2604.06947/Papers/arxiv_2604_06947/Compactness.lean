module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Park Junhu, Youngsoo Ha, Myungjoo Kang,
   "Continuum dynamics from quantised interaction rules", arXiv:2604.06947,
   https://arxiv.org/abs/2604.06947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Helly.Selection
public import Papers.arxiv_2604_06947.KruzkovEntropy

import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Space-Time Helly Compactness for Reconstructed FQNM Trajectories

Space-time $L^1_{\mathrm{loc}}$ compactness (Theorem 2.7, first half)
for piecewise-constant reconstructions `fqnmSpaceTimeField` of monotone conservative FQNM
trajectories:
1. Diagonal Helly selection (`BoundedVariationOn.exists_subseq_tendsto_Icc`) across all countable
   dyadic times $t_r = p / 2^k \ge 0$ and compact spatial intervals $[-R, R]$.
2. Extension from dyadic times to all $t \ge 0$ via uniform $L^1([-R, R])$ time-continuity
   (`fqnmSpaceTimeField_l1_Icc_time_le`), yielding a jointly measurable limit $u(t, x)$ with
   uniform $L^\infty$ bound, $L^1_{\mathrm{loc}}(\mathbb{R})$ Lipschitz time-continuity, initial
   trace matching $u_0$, and almost-everywhere space-time convergence along a subsequence.

## Main declarations

- `Papers.arxiv_2604_06947.fqnmSpaceTimeField_exists_subseq_tendsto_l1_loc`.

## Source correspondence

- `main.tex` (`arXiv:2604.06947`, Section 2.2):
  - `\label{thm:convergence}`: compactness of reconstructed FQNM solutions along subsequences as
    $\delta, \Delta x, \Delta t \to 0$ with fixed CFL ratio and $\delta / \Delta x \to 0$.

## Formalization Notes

None in this module (builds on the repaired CFL stability condition in
`Papers/arxiv_2604_06947/StabilityAndErrata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2604_06947

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter Topology

section SpaceTimeHellyCompactness

/-- Countable enumeration of nonnegative dyadic rationals $p / 2^k \ge 0$. -/
private noncomputable def dyadicTime (r : ℕ) : ℝ :=
  ((Nat.unpair r).1 : ℝ) / (2 : ℝ) ^ (Nat.unpair r).2

private lemma dyadicTime_nonneg (r : ℕ) : 0 ≤ dyadicTime r :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)

private lemma dyadicTime_pair (p k : ℕ) :
    dyadicTime (Nat.pair p k) = (p : ℝ) / (2 : ℝ) ^ k := by
  simp [dyadicTime, Nat.unpair_pair]

private noncomputable def dyadicIndex (t : ℝ) (k : ℕ) : ℕ :=
  Nat.pair ⌊max t 0 * (2 : ℝ) ^ k⌋₊ k

private lemma dyadicTime_dyadicIndex_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    dyadicTime (dyadicIndex t k) ≤ t := by
  rw [dyadicIndex, dyadicTime_pair, div_le_iff₀ (pow_pos (by norm_num) k)]
  simpa [max_eq_left ht] using Nat.floor_le (mul_nonneg ht (pow_nonneg (by norm_num) k))

private lemma sub_dyadicTime_dyadicIndex_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    t - dyadicTime (dyadicIndex t k) ≤ (1 / 2 : ℝ) ^ k := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hfl : t * (2 : ℝ) ^ k - 1 < (⌊max t 0 * (2 : ℝ) ^ k⌋₊ : ℝ) := by
    have h1 := Nat.lt_floor_add_one (max t 0 * (2 : ℝ) ^ k)
    rw [max_eq_left ht] at h1 ⊢
    linarith
  rw [dyadicIndex, dyadicTime_pair, one_div_pow]
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2pos]
  linarith

private lemma measurable_dyadicIndex (k : ℕ) : Measurable (fun t : ℝ ↦ dyadicIndex t k) := by
  have hfl : Measurable (fun t : ℝ ↦ ⌊max t 0 * (2 : ℝ) ^ k⌋₊) := by
    have heq : (fun t : ℝ ↦ ⌊max t 0 * (2 : ℝ) ^ k⌋₊) =
        fun t : ℝ ↦ ⌊max t 0 * (2 : ℝ) ^ k⌋.toNat := by
      ext t
      rcases le_total 0 (max t 0 * (2 : ℝ) ^ k) with hy | hy
      · rw [← Int.natCast_floor_eq_floor hy, Int.toNat_natCast]
      · rw [Nat.floor_of_nonpos hy, Int.toNat_of_nonpos (Int.floor_nonpos hy)]
    rw [heq]
    refine (measurable_of_countable (f := fun z : ℤ ↦ z.toNat)).comp ?_
    refine (measurable_to_countable fun y : ℝ ↦ ?_).comp
      ((measurable_id.max measurable_const).mul_const ((2 : ℝ) ^ k))
    change MeasurableSet ((fun x : ℝ ↦ ⌊x⌋) ⁻¹' ({⌊y⌋} : Set ℤ))
    have hpre : (fun x : ℝ ↦ ⌊x⌋) ⁻¹' ({⌊y⌋} : Set ℤ) =
        Set.Ico ((⌊y⌋ : ℝ)) ((⌊y⌋ : ℝ) + 1) := by
      ext x; simp
    rw [hpre]; exact measurableSet_Ico
  exact (measurable_of_countable (f := fun p : ℕ ↦ Nat.pair p k)).comp hfl

private def nestedSubseq (step : ℕ → (ℕ → ℕ) → (ℕ → ℕ)) : ℕ → ℕ → ℕ
  | 0 => id
  | m + 1 => step m (nestedSubseq step m)

private lemma nestedSubseq_strictMono {step : ℕ → (ℕ → ℕ) → (ℕ → ℕ)}
    (hstep : ∀ m ψ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ step m ψ = ψ ∘ φ) (m : ℕ) :
    StrictMono (nestedSubseq step m) := by
  induction m with
  | zero => exact strictMono_id
  | succ m ih =>
    obtain ⟨φ, hφ, heq⟩ := hstep m (nestedSubseq step m) ih
    rw [nestedSubseq, heq]
    exact ih.comp hφ

private lemma nestedSubseq_factors {step : ℕ → (ℕ → ℕ) → (ℕ → ℕ)}
    (hstep : ∀ m ψ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ step m ψ = ψ ∘ φ)
    (m k : ℕ) :
    ∃ (θ : ℕ → ℕ), StrictMono θ ∧
      nestedSubseq step (m + k) = (nestedSubseq step m) ∘ θ := by
  induction k with
  | zero => exact ⟨id, strictMono_id, rfl⟩
  | succ k ih =>
    obtain ⟨θ, hθ, heq⟩ := ih
    obtain ⟨φ, hφ, hstep_eq⟩ := hstep (m + k) (nestedSubseq step (m + k))
      (nestedSubseq_strictMono hstep (m + k))
    refine ⟨θ ∘ φ, hθ.comp hφ, ?_⟩
    rw [Nat.add_succ, nestedSubseq, hstep_eq, heq, Function.comp_assoc]

private lemma diag_strictMono {step : ℕ → (ℕ → ℕ) → (ℕ → ℕ)}
    (hstep : ∀ m ψ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ step m ψ = ψ ∘ φ) :
    StrictMono (fun n : ℕ ↦ nestedSubseq step n n) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  obtain ⟨φ, hφ, heq⟩ := hstep n (nestedSubseq step n) (nestedSubseq_strictMono hstep n)
  have h1 : nestedSubseq step (n + 1) (n + 1) = nestedSubseq step n (φ (n + 1)) := by
    rw [nestedSubseq, heq]; rfl
  rw [h1]
  refine (nestedSubseq_strictMono hstep n) ?_
  exact lt_of_le_of_lt (hφ.id_le n) (hφ (Nat.lt_succ_self n))

private lemma diag_tail_factors {step : ℕ → (ℕ → ℕ) → (ℕ → ℕ)}
    (hstep : ∀ m ψ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ step m ψ = ψ ∘ φ)
    (m : ℕ) :
    ∃ (θ : ℕ → ℕ), StrictMono θ ∧
      ∀ k : ℕ, nestedSubseq step (m + k) (m + k) = nestedSubseq step m (θ k) := by
  have hex : ∀ k : ℕ, ∃ j : ℕ, nestedSubseq step (m + k) (m + k) = nestedSubseq step m j := by
    intro k
    obtain ⟨θk, _, heqk⟩ := nestedSubseq_factors hstep m k
    exact ⟨θk (m + k), congrFun heqk (m + k)⟩
  choose θ hθ_eq using hex
  have hθ_mono : StrictMono θ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hlt : nestedSubseq step (m + k) (m + k) <
        nestedSubseq step (m + (k + 1)) (m + (k + 1)) :=
      (diag_strictMono hstep) (by omega)
    rw [hθ_eq k, hθ_eq (k + 1)] at hlt
    exact (nestedSubseq_strictMono hstep m).lt_iff_lt.mp hlt
  exact ⟨θ, hθ_mono, hθ_eq⟩

private lemma real_liminf_eq_of_tendsto {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    Filter.liminf u atTop = L :=
  hu.liminf_eq

private lemma measurable_comp_dyadicIndex {w : ℕ → ℝ → ℝ} (hw : ∀ r, Measurable (w r)) (k : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ w (dyadicIndex p.1 k) p.2) := by
  intro S hS
  have heq : (fun p : ℝ × ℝ ↦ w (dyadicIndex p.1 k) p.2) ⁻¹' S =
      ⋃ r : ℕ, ((dyadicIndex · k) ⁻¹' ({r} : Set ℕ)) ×ˢ ((w r) ⁻¹' S) := by
    ext ⟨t, x⟩
    simp
  rw [heq]
  refine MeasurableSet.iUnion fun r ↦ ?_
  exact ((measurable_dyadicIndex k) (measurableSet_singleton r)).prod ((hw r) hS)

/-- **Space-time Helly compactness for reconstructed FQNM trajectories**:
Suppose a sequence of monotone conservative FQNM discretizations $(N_m, \Delta x_m, \Delta t_m,
\delta_m, q_{0,m})$ satisfies $\Delta x_m, \Delta t_m, \delta_m \to 0$, domain expansion
$N_m \Delta x_m \to \infty$, fixed CFL ratio $\Delta t_m = \lambda \Delta x_m$ ($\lambda > 0$),
uniform initial $L^\infty$ bound $\delta_m |q_{0,m}(i)| \le M$, uniform initial BV bound
$\delta_m \mathrm{TV}(q_{0,m}) \le V$, and initial $L^1_{\mathrm{loc}}(\mathbb{R})$ convergence
$u_m(0, \cdot) \to u_0$. Then there exist a strictly increasing subsequence $\varphi : \mathbb{N}
\to \mathbb{N}$ and a jointly Borel measurable limit $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
with $|u(t, x)| \le M$ such that:
1. $u_{\varphi(k)}(t, x) \to u(t, x)$ for almost every $(t, x) \in (0, \infty) \times \mathbb{R}$;
2. for every $t \ge 0$ and $R > 0$, $\int_{-R}^R |u_{\varphi(k)}(t, x) - u(t, x)|\,dx \to 0$;
3. for every $t_1, t_2 \ge 0$ and $R > 0$,
   $\int_{-R}^R |u(t_2, x) - u(t_1, x)|\,dx \le \frac{2 V}{\lambda} |t_2 - t_1|$;
4. $u(0, \cdot) =^{\text{a.e.}} u_0$ on $\mathbb{R}$. -/
theorem fqnmSpaceTimeField_exists_subseq_tendsto_l1_loc
    {N : ℕ → ℕ} [∀ m, NeZero (N m)]
    {ϕPos ϕNeg : ℕ → ℤ → ℤ}
    (hPos : ∀ m, Monotone (ϕPos m)) (hNeg : ∀ m, Antitone (ϕNeg m))
    (hcfl : ∀ m, HasDiscreteCFLSlope (ϕPos m) (ϕNeg m))
    {dx dt δ : ℕ → ℝ} (hdx : ∀ m, 0 < dx m) (hdt : ∀ m, 0 < dt m) (hδ : ∀ m, 0 < δ m)
    {lam : ℝ} (hlam : 0 < lam) (hdt_eq : ∀ m, dt m = lam * dx m)
    (hdx_lim : Tendsto dx atTop (𝓝 0)) (hdt_lim : Tendsto dt atTop (𝓝 0))
    (hper_lim : Tendsto (fun m ↦ (N m : ℝ) * dx m) atTop atTop)
    (q₀ : ∀ m, ZMod (N m) → ℤ)
    {M V : ℝ} (hM0 : 0 ≤ M) (hV0 : 0 ≤ V)
    (hM_init : ∀ m (i : ZMod (N m)), δ m * |(q₀ m i : ℝ)| ≤ M)
    (hV_init : ∀ m, δ m * (tvInt (q₀ m) : ℝ) ≤ V)
    {u₀ : ℝ → ℝ} (hu₀_loc : LocallyIntegrable u₀ volume)
    (hu₀_lim : ∀ R : ℝ, 0 < R →
      Tendsto (fun m ↦ ∫ x in Set.Icc (-R) R,
        |fqnmSpaceTimeField (dt m) (dx m) (δ m) (countFlux (ϕPos m) (ϕNeg m)) (q₀ m) 0 x -
          u₀ x|) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (u : ℝ → ℝ → ℝ),
      StrictMono φ ∧
      Measurable (Function.uncurry u) ∧
      (∀ t x : ℝ, |u t x| ≤ M) ∧
      (∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)),
        Tendsto (fun k ↦
          fqnmSpaceTimeField (dt (φ k)) (dx (φ k)) (δ (φ k))
            (countFlux (ϕPos (φ k)) (ϕNeg (φ k))) (q₀ (φ k)) p.1 p.2)
          atTop (𝓝 (u p.1 p.2))) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ R : ℝ, 0 < R →
        Tendsto (fun k ↦ ∫ x in Set.Icc (-R) R,
          |fqnmSpaceTimeField (dt (φ k)) (dx (φ k)) (δ (φ k))
            (countFlux (ϕPos (φ k)) (ϕNeg (φ k))) (q₀ (φ k)) t x - u t x|)
          atTop (𝓝 0)) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → ∀ R : ℝ, 0 < R →
        ∫ x in Set.Icc (-R) R, |u t₂ x - u t₁ x| ≤ (2 * V / lam) * |t₂ - t₁|) ∧
      u 0 =ᵐ[volume] u₀ := by
  let uSeq : ℕ → ℝ → ℝ → ℝ := fun m t x ↦
    fqnmSpaceTimeField (dt m) (dx m) (δ m) (countFlux (ϕPos m) (ϕNeg m)) (q₀ m) t x
  have huSeq_meas : ∀ m, Measurable (Function.uncurry (uSeq m)) := fun m ↦
    fqnmSpaceTimeField_measurable _ _ _ _ _
  have hmono : ∀ m, Monotone (fqnmStep1D (N := N m) (countFlux (ϕPos m) (ϕNeg m))) := fun m ↦
    monotone_fqnmStep1D (hPos m) (hNeg m) (hcfl m)
  have huSeq_bd : ∀ m t x, |uSeq m t x| ≤ M := by
    intro m t x
    let Mℤ : ℤ := ⌊M / δ m⌋
    have hM_cell : ∀ i : ZMod (N m), |q₀ m i| ≤ Mℤ := fun i ↦ by
      rw [Int.le_floor, le_div_iff₀ (hδ m), mul_comm]
      exact_mod_cast hM_init m i
    refine (fqnmSpaceTimeField_abs_le (hmono m) (hδ m).le (dt m) (dx m)
      (q₀ m) hM_cell t x).trans ?_
    have hfl : (Mℤ : ℝ) ≤ M / δ m := Int.floor_le (M / δ m)
    calc
      δ m * (Mℤ : ℝ) ≤ δ m * (M / δ m) := mul_le_mul_of_nonneg_left hfl (hδ m).le
      _ = M := mul_div_cancel₀ M (hδ m).ne'
  -- Step 1: Diagonal Helly extraction at all dyadic times and integer spatial intervals
  have hex_step : ∀ (idx : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ g : ℝ → ℝ, ∀ x ∈ Set.Icc (-(((Nat.unpair idx).2 + 1 : ℕ) : ℝ))
          (((Nat.unpair idx).2 + 1 : ℕ) : ℝ),
          Tendsto (fun j ↦ uSeq ((ψ ∘ φ) j) (dyadicTime (Nat.unpair idx).1) x)
            atTop (𝓝 (g x)) := by
    intro idx ψ hψ
    let r := (Nat.unpair idx).1
    let R : ℝ := ((Nat.unpair idx).2 + 1 : ℕ)
    have hR : 0 < R := by positivity
    have hev : ∀ᶠ m in atTop, 2 * R + 2 * dx m ≤ (N m : ℝ) * dx m := by
      have h1 := hdx_lim.const_mul 2
      have h2 : Tendsto (fun m ↦ 2 * R + 2 * dx m) atTop (𝓝 (2 * R + 2 * 0)) :=
        tendsto_const_nhds.add h1
      have hlt : 2 * R + 2 * 0 < 2 * R + 1 := by linarith
      have h3 : ∀ᶠ m in atTop, 2 * R + 2 * dx m < 2 * R + 1 :=
        h2.eventually (gt_mem_nhds hlt)
      have h4 : ∀ᶠ m in atTop, 2 * R + 1 ≤ (N m : ℝ) * dx m :=
        hper_lim.eventually (eventually_ge_atTop (2 * R + 1))
      filter_upwards [h3, h4] with m hm3 hm4
      linarith
    rw [Filter.eventually_atTop] at hev
    obtain ⟨m₀, hm₀⟩ := hev
    let Vnn : ℝ≥0 := ⟨V, hV0⟩
    have hhelly := BoundedVariationOn.exists_subseq_tendsto_Icc
      (f := fun j x ↦ uSeq (ψ (j + m₀)) (dyadicTime r) x)
      (a := -R) (b := R) (M := M) (V := Vnn)
      (fun j ↦ by rw [Real.norm_eq_abs]; exact huSeq_bd _ _ _)
      (fun j ↦ by
        have hidx_ge : m₀ ≤ ψ (j + m₀) := (Nat.le_add_left m₀ j).trans (hψ.id_le (j + m₀))
        have hbv := eVariationOn_fqnmSpaceTimeField_Icc_le (dt := dt (ψ (j + m₀)))
          (hmono (ψ (j + m₀))) (hdx (ψ (j + m₀)))
          (hδ (ψ (j + m₀))).le hR (hm₀ (ψ (j + m₀)) hidx_ge) (q₀ (ψ (j + m₀))) (dyadicTime r)
        rw [show (Vnn : ℝ≥0∞) = ENNReal.ofReal V from (ENNReal.ofReal_eq_coe_nnreal hV0).symm]
        exact hbv.trans (ENNReal.ofReal_le_ofReal (hV_init (ψ (j + m₀)))))
    obtain ⟨φ₀, g, hφ₀, -, hconv, -, -⟩ := hhelly
    refine ⟨fun j ↦ φ₀ j + m₀, ?_, g, fun x hx ↦ hconv x hx⟩
    intro a b hab
    exact Nat.add_lt_add_right (hφ₀ hab) m₀
  classical
  let stepHelly : ℕ → (ℕ → ℕ) → (ℕ → ℕ) := fun idx ψ ↦
    if h : StrictMono ψ then ψ ∘ (hex_step idx ψ h).choose else ψ
  have hstep_sub : ∀ idx ψ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ stepHelly idx ψ = ψ ∘ φ := fun idx ψ hψ ↦
    ⟨(hex_step idx ψ hψ).choose, (hex_step idx ψ hψ).choose_spec.1,
      by simp only [stepHelly, dite_eq_left, hψ]⟩
  let ψDiag : ℕ → ℕ := fun n ↦ nestedSubseq stepHelly n n
  have hψDiag_mono : StrictMono ψDiag := diag_strictMono hstep_sub
  have hconv_dyadic : ∀ (r : ℕ) (x : ℝ),
      ∃ L : ℝ, Tendsto (fun j ↦ uSeq (ψDiag j) (dyadicTime r) x) atTop (𝓝 L) := by
    intro r x
    let k : ℕ := ⌊|x|⌋₊
    let idx : ℕ := Nat.pair r k
    obtain ⟨θ, hθ_mono, hθ_eq⟩ := diag_tail_factors hstep_sub (idx + 1)
    have hsm := nestedSubseq_strictMono hstep_sub idx
    obtain ⟨g, hg⟩ := (hex_step idx (nestedSubseq stepHelly idx) hsm).choose_spec.2
    have hidx1 : (Nat.unpair idx).1 = r := by simp [idx, Nat.unpair_pair]
    have hidx2 : (Nat.unpair idx).2 = k := by simp [idx, Nat.unpair_pair]
    have hx_mem : x ∈ Set.Icc (-(((Nat.unpair idx).2 + 1 : ℕ) : ℝ))
        (((Nat.unpair idx).2 + 1 : ℕ) : ℝ) := by
      rw [hidx2]
      have hlt : |x| < (k : ℝ) + 1 := Nat.lt_floor_add_one |x|
      have habs := abs_lt.mp hlt
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hsub_conv :
        Tendsto (fun j ↦ uSeq (ψDiag (j + (idx + 1))) (dyadicTime r) x) atTop (𝓝 (g x)) := by
      have h1 := (hg x hx_mem).comp hθ_mono.tendsto_atTop
      refine h1.congr fun j ↦ ?_
      have hstep_eq : nestedSubseq stepHelly (idx + 1) (θ j) =
          (nestedSubseq stepHelly idx ∘
            (hex_step idx (nestedSubseq stepHelly idx) hsm).choose) (θ j) := by
        change stepHelly idx (nestedSubseq stepHelly idx) (θ j) = _
        simp only [stepHelly, dite_eq_left, hsm]
      simp only [Function.comp_apply, ψDiag, Nat.add_comm j (idx + 1), hθ_eq j, hstep_eq, hidx1]
    refine ⟨g x, ?_⟩
    rw [← tendsto_add_atTop_iff_nat (idx + 1)]
    exact hsub_conv
  let w : ℕ → ℝ → ℝ := fun r x ↦ Filter.liminf (fun j ↦ uSeq (ψDiag j) (dyadicTime r) x) atTop
  have hw_tendsto : ∀ r x,
      Tendsto (fun j ↦ uSeq (ψDiag j) (dyadicTime r) x) atTop (𝓝 (w r x)) := by
    intro r x
    obtain ⟨L, hL⟩ := hconv_dyadic r x
    have hlim : w r x = L := real_liminf_eq_of_tendsto hL
    rwa [hlim]
  have hw_bd : ∀ r x, |w r x| ≤ M := fun r x ↦
    le_of_tendsto (hw_tendsto r x).abs (Eventually.of_forall fun j ↦ huSeq_bd _ _ _)
  have hw_meas : ∀ r, Measurable (w r) := by
    intro r
    have hlim_eq : w r = fun x ↦
        (Filter.liminf (fun j ↦ ENNReal.ofReal (uSeq (ψDiag j) (dyadicTime r) x + M))
          atTop).toReal - M := by
      ext x
      have ht : Tendsto (fun j ↦ ENNReal.ofReal (uSeq (ψDiag j) (dyadicTime r) x + M))
          atTop (𝓝 (ENNReal.ofReal (w r x + M))) :=
        ENNReal.tendsto_ofReal ((hw_tendsto r x).add_const M)
      rw [ht.liminf_eq, ENNReal.toReal_ofReal (by linarith [(abs_le.mp (hw_bd r x)).1])]
      ring
    rw [hlim_eq]
    refine ((Measurable.liminf fun j ↦ ?_).ennreal_toReal).sub_const M
    exact ENNReal.measurable_ofReal.comp
      (((huSeq_meas (ψDiag j)).comp (measurable_const.prodMk measurable_id)).add_const M)
  -- Step 2: Uniform L^1([-R, R]) Lipschitz bound on dyadic times
  have hdt_sub_lim : Tendsto (fun j ↦ dt (ψDiag j)) atTop (𝓝 0) :=
    hdt_lim.comp hψDiag_mono.tendsto_atTop
  have hev_per_diag : ∀ R : ℝ, ∀ᶠ j in atTop,
      2 * R + 2 * dx (ψDiag j) ≤ (N (ψDiag j) : ℝ) * dx (ψDiag j) := by
    intro R
    have h1 : Tendsto (fun j ↦ 2 * R + 2 * dx (ψDiag j)) atTop (𝓝 (2 * R + 2 * 0)) :=
      tendsto_const_nhds.add ((hdx_lim.comp hψDiag_mono.tendsto_atTop).const_mul 2)
    have h2 := h1.eventually (gt_mem_nhds (by linarith : 2 * R + 2 * 0 < 2 * R + 1))
    have h3 := (hper_lim.comp hψDiag_mono.tendsto_atTop).eventually
      (eventually_ge_atTop (2 * R + 1))
    filter_upwards [h2, h3] with j hj2 hj3
    dsimp only [Function.comp_apply] at hj3
    linarith
  have hstep_time_bound : ∀ (t₁ t₂ : ℝ), 0 ≤ t₁ → 0 ≤ t₂ → ∀ (R : ℝ), 0 < R →
      ∀ᶠ j in atTop,
        ∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) t₂ x - uSeq (ψDiag j) t₁ x| ≤
          (2 * V / lam) * (|t₂ - t₁| + dt (ψDiag j)) := by
    intro t₁ t₂ ht₁ ht₂ R hR
    filter_upwards [hev_per_diag R] with j hj_per
    have hlam_ratio : dx (ψDiag j) / dt (ψDiag j) = 1 / lam := by
      rw [hdt_eq (ψDiag j)]
      field_simp [hlam.ne', (hdx (ψDiag j)).ne']
    have hcoef :
        2 * (δ (ψDiag j) * (tvInt (q₀ (ψDiag j)) : ℝ)) * (1 / lam) ≤ 2 * V / lam := by
      have hV := hV_init (ψDiag j)
      have hrew : 2 * (δ (ψDiag j) * (tvInt (q₀ (ψDiag j)) : ℝ)) * (1 / lam) =
          2 * (δ (ψDiag j) * (tvInt (q₀ (ψDiag j)) : ℝ)) / lam := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith) hlam.le
    rcases le_total t₁ t₂ with h12 | h21
    · have h1 := fqnmSpaceTimeField_l1_Icc_time_le (hPos (ψDiag j)) (hNeg (ψDiag j))
        (hcfl (ψDiag j)) (hdt (ψDiag j)) (hdx (ψDiag j)) (hδ (ψDiag j)) hR hj_per
        (q₀ (ψDiag j)) ht₁ h12
      dsimp only at h1
      rw [hlam_ratio] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr h12)]
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef (by linarith [(hdt (ψDiag j)).le]))
    · have h1 := fqnmSpaceTimeField_l1_Icc_time_le (hPos (ψDiag j)) (hNeg (ψDiag j))
        (hcfl (ψDiag j)) (hdt (ψDiag j)) (hdx (ψDiag j)) (hδ (ψDiag j)) hR hj_per
        (q₀ (ψDiag j)) ht₂ h21
      dsimp only at h1
      rw [hlam_ratio] at h1
      rw [abs_of_nonpos (sub_nonpos.mpr h21), neg_sub]
      have hsym : ∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) t₂ x - uSeq (ψDiag j) t₁ x| =
          ∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) t₁ x - uSeq (ψDiag j) t₂ x| :=
        setIntegral_congr_fun measurableSet_Icc fun x _ ↦ abs_sub_comm _ _
      rw [hsym]
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef (by linarith [(hdt (ψDiag j)).le]))
  have hw_l1_dyadic : ∀ (r₁ r₂ : ℕ) (R : ℝ), 0 < R →
      ∫ x in Set.Icc (-R) R, |w r₂ x - w r₁ x| ≤
        (2 * V / lam) * |dyadicTime r₂ - dyadicTime r₁| := by
    intro r₁ r₂ R hR
    have hstep := hstep_time_bound (dyadicTime r₁) (dyadicTime r₂)
      (dyadicTime_nonneg r₁) (dyadicTime_nonneg r₂) R hR
    rw [Filter.eventually_atTop] at hstep
    obtain ⟨j₀, hj₀⟩ := hstep
    have hdct : Tendsto (fun j ↦ ∫ x in Set.Icc (-R) R,
        |uSeq (ψDiag j) (dyadicTime r₂) x - uSeq (ψDiag j) (dyadicTime r₁) x|)
        atTop (𝓝 (∫ x in Set.Icc (-R) R, |w r₂ x - w r₁ x|)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M) ?_
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_ ?_
      · intro j
        exact (measurable_norm.comp
          (((huSeq_meas (ψDiag j)).comp (measurable_const.prodMk measurable_id)).sub
           ((huSeq_meas (ψDiag j)).comp
             (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
      · intro j
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_abs]
        linarith [abs_sub (uSeq (ψDiag j) (dyadicTime r₂) x) (uSeq (ψDiag j) (dyadicTime r₁) x),
          huSeq_bd (ψDiag j) (dyadicTime r₂) x, huSeq_bd (ψDiag j) (dyadicTime r₁) x]
      · filter_upwards with x
        exact ((hw_tendsto r₂ x).sub (hw_tendsto r₁ x)).abs
    have hlim_rhs :
        Tendsto (fun j ↦ (2 * V / lam) * (|dyadicTime r₂ - dyadicTime r₁| + dt (ψDiag j)))
          atTop (𝓝 ((2 * V / lam) * |dyadicTime r₂ - dyadicTime r₁|)) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add hdt_sub_lim)
    exact le_of_tendsto_of_tendsto'
      (hdct.comp (tendsto_add_atTop_nat j₀)) (hlim_rhs.comp (tendsto_add_atTop_nat j₀))
      fun j ↦ hj₀ (j + j₀) (Nat.le_add_left j₀ j)
  -- Step 3: Extend to all times t ≥ 0 via ENNReal liminf along dyadic approximations
  let u : ℝ → ℝ → ℝ := fun t x ↦
    if 0 ≤ t then
      (Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (w (dyadicIndex t k) x + M)) atTop).toReal - M
    else 0
  have hu_bd : ∀ t x, |u t x| ≤ M := by
    intro t x
    dsimp only [u]
    split_ifs with ht
    · have hle_2M :
          Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (w (dyadicIndex t k) x + M)) atTop ≤
            ENNReal.ofReal (2 * M) := by
        refine Filter.liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ ?_).frequently
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [(abs_le.mp (hw_bd (dyadicIndex t k) x)).2]
      have htoReal_le :
          (Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (w (dyadicIndex t k) x + M))
            atTop).toReal ≤ 2 * M := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_2M
        rwa [ENNReal.toReal_ofReal (by linarith)] at h1
      have htoReal_nonneg :
          0 ≤ (Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (w (dyadicIndex t k) x + M))
            atTop).toReal := ENNReal.toReal_nonneg
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simpa using hM0
  have hu_meas : Measurable (Function.uncurry u) := by
    have hlim_meas : Measurable (fun p : ℝ × ℝ ↦
        (Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (w (dyadicIndex p.1 k) p.2 + M))
          atTop).toReal - M) :=
      ((Measurable.liminf fun k ↦ ENNReal.measurable_ofReal.comp
        ((measurable_comp_dyadicIndex hw_meas k).add_const M)).ennreal_toReal).sub_const M
    exact hlim_meas.ite (measurableSet_le measurable_const measurable_fst) measurable_const
  have hu_dyadic_l1 : ∀ {t : ℝ}, 0 ≤ t → ∀ {R : ℝ}, 0 < R → ∀ k : ℕ,
      ∫ x in Set.Icc (-R) R, |w (dyadicIndex t k) x - u t x| ≤
        (2 * V / lam) * (1 / 2 : ℝ) ^ k := by
    intro t ht R hR k
    let μ : Measure ℝ := volume.restrict (Set.Icc (-R) R)
    have hVlam0 : 0 ≤ 2 * V / lam := div_nonneg (mul_nonneg (by norm_num) hV0) hlam.le
    have hdiff_dyadic : ∀ n m : ℕ,
        |dyadicTime (dyadicIndex t n) - dyadicTime (dyadicIndex t (n + m))| ≤
          (1 / 2 : ℝ) ^ n := by
      intro n m
      have hle1 := dyadicTime_dyadicIndex_le ht (n + m)
      have hle2 := dyadicTime_dyadicIndex_le ht n
      have hsub1 := sub_dyadicTime_dyadicIndex_le ht (n + m)
      have hsub2 := sub_dyadicTime_dyadicIndex_le ht n
      have hpow : (1 / 2 : ℝ) ^ (n + m) ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n m)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlint_pair : ∀ n m : ℕ,
        ∫⁻ x, ENNReal.ofReal |w (dyadicIndex t n) x - w (dyadicIndex t (n + m)) x| ∂μ ≤
          ENNReal.ofReal ((2 * V / lam) * (1 / 2 : ℝ) ^ n) := by
      intro n m
      have hint_nm : IntegrableOn
          (fun x ↦ |w (dyadicIndex t n) x - w (dyadicIndex t (n + m)) x|)
          (Set.Icc (-R) R) volume :=
        IntegrableOn.of_bound isCompact_Icc.measure_lt_top
          (measurable_norm.comp ((hw_meas _).sub (hw_meas _))).aestronglyMeasurable
          (2 * M) (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            linarith [abs_sub (w (dyadicIndex t n) x) (w (dyadicIndex t (n + m)) x),
              hw_bd (dyadicIndex t n) x, hw_bd (dyadicIndex t (n + m)) x])
      rw [← ofReal_integral_eq_lintegral_ofReal hint_nm
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal
        ((hw_l1_dyadic (dyadicIndex t (n + m)) (dyadicIndex t n) R hR).trans ?_)
      exact mul_le_mul_of_nonneg_left (hdiff_dyadic n m) hVlam0
    -- Summable L^1 increments imply a.e. Cauchy convergence of m ↦ w (dyadicIndex t m) x
    let gStep : ℕ → ℝ → ℝ≥0∞ := fun m x ↦
      ENNReal.ofReal |w (dyadicIndex t m) x - w (dyadicIndex t (m + 1)) x|
    have hgStep_meas : ∀ m, Measurable (gStep m) := fun m ↦
      ENNReal.measurable_ofReal.comp (measurable_norm.comp ((hw_meas _).sub (hw_meas _)))
    have htsum_lt_top : ∫⁻ x, ∑' m : ℕ, gStep m x ∂μ ≠ ⊤ := by
      rw [lintegral_tsum fun m ↦ (hgStep_meas m).aemeasurable]
      have hgeom : Summable (fun m : ℕ ↦ (2 * V / lam) * (1 / 2 : ℝ) ^ m) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * V / lam)
      have hle_tsum : ∑' m : ℕ, ∫⁻ x, gStep m x ∂μ ≤
          ∑' m : ℕ, ENNReal.ofReal ((2 * V / lam) * (1 / 2 : ℝ) ^ m) :=
        tsum_le_tsum fun m ↦ hlint_pair m 1
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ mul_nonneg hVlam0 (pow_nonneg (by norm_num) m)) hgeom] at hle_tsum
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_tsum
    have hae_fin : ∀ᵐ x ∂μ, ∑' m : ℕ, gStep m x < ⊤ :=
      ae_lt_top (Measurable.tsum hgStep_meas) htsum_lt_top
    let f : ℕ → ℝ → ℝ≥0∞ := fun m x ↦
      ENNReal.ofReal |w (dyadicIndex t k) x - w (dyadicIndex t (k + m)) x|
    have hf_meas : ∀ m, Measurable (f m) := fun m ↦
      ENNReal.measurable_ofReal.comp (measurable_norm.comp ((hw_meas _).sub (hw_meas _)))
    have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal |w (dyadicIndex t k) x - u t x| ≤
        Filter.liminf (fun m ↦ f m x) atTop := by
      filter_upwards [hae_fin] with x hx
      have hsum_dist : Summable (fun m : ℕ ↦
          dist (w (dyadicIndex t m) x) (w (dyadicIndex t (m + 1)) x)) := by
        have h1 := ENNReal.summable_toReal hx.ne
        refine h1.congr fun m ↦ ?_
        rw [Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)]
      have hcauchy : CauchySeq (fun m : ℕ ↦ w (dyadicIndex t m) x) :=
        cauchySeq_of_summable_dist hsum_dist
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hL_bd : |L| ≤ M :=
        le_of_tendsto hL.abs (Eventually.of_forall fun m ↦ hw_bd (dyadicIndex t m) x)
      have hu_eq : u t x = L := by
        have ht_enn : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (w (dyadicIndex t m) x + M))
            atTop (𝓝 (ENNReal.ofReal (L + M))) :=
          ENNReal.tendsto_ofReal (hL.add_const M)
        have hLM : 0 ≤ L + M := by linarith [(abs_le.mp hL_bd).1]
        simp only [u, ht, ↓reduceIte, ht_enn.liminf_eq, ENNReal.toReal_ofReal hLM]
        ring
      have hL_shift : Tendsto (fun m : ℕ ↦ w (dyadicIndex t (k + m)) x) atTop (𝓝 (u t x)) := by
        rw [hu_eq]
        have hcomp := hL.comp (tendsto_add_atTop_nat k)
        exact hcomp.congr fun m ↦ by simp only [Function.comp_apply, Nat.add_comm k m]
      have hf_lim : Tendsto (fun m ↦ f m x) atTop
          (𝓝 (ENNReal.ofReal |w (dyadicIndex t k) x - u t x|)) :=
        ENNReal.tendsto_ofReal ((tendsto_const_nhds.sub hL_shift).abs)
      exact hf_lim.liminf_eq.ge
    have hfatou : ∫⁻ x, ENNReal.ofReal |w (dyadicIndex t k) x - u t x| ∂μ ≤
        ENNReal.ofReal ((2 * V / lam) * (1 / 2 : ℝ) ^ k) := by
      calc
        ∫⁻ x, ENNReal.ofReal |w (dyadicIndex t k) x - u t x| ∂μ
          ≤ ∫⁻ x, Filter.liminf (fun m ↦ f m x) atTop ∂μ := lintegral_mono_ae hpt
        _ ≤ Filter.liminf (fun m ↦ ∫⁻ x, f m x ∂μ) atTop := lintegral_liminf_le hf_meas
        _ ≤ ENNReal.ofReal ((2 * V / lam) * (1 / 2 : ℝ) ^ k) :=
            Filter.liminf_le_of_frequently_le'
              (Eventually.of_forall fun m ↦ hlint_pair k m).frequently
    have hint_lim : IntegrableOn (fun x ↦ |w (dyadicIndex t k) x - u t x|)
        (Set.Icc (-R) R) volume :=
      IntegrableOn.of_bound isCompact_Icc.measure_lt_top
        (measurable_norm.comp ((hw_meas _).sub
          (hu_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
        (2 * M) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          linarith [abs_sub (w (dyadicIndex t k) x) (u t x),
            hw_bd (dyadicIndex t k) x, hu_bd t x])
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lim
      (Eventually.of_forall fun _ ↦ abs_nonneg _)] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hVlam0 (pow_nonneg (by norm_num) k))).mp hfatou
  -- Step 4: L^1([-R, R]) convergence along ψDiag at every time t ≥ 0
  have hconv_slice : ∀ t : ℝ, 0 ≤ t → ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ ∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) t x - u t x|) atTop (𝓝 0) := by
    intro t ht R hR
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hVlam0 : 0 ≤ 2 * V / lam := div_nonneg (mul_nonneg (by norm_num) hV0) hlam.le
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (4 * V / lam) * (1 / 2 : ℝ) ^ k < ε / 2 := by
      have htend : Tendsto (fun k : ℕ ↦ (4 * V / lam) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
            (by norm_num) (by norm_num))
      exact (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).exists
    let rk := dyadicIndex t k
    have hstep_rk := hstep_time_bound (dyadicTime rk) t (dyadicTime_nonneg rk) ht R hR
    have hdct_rk : Tendsto (fun j ↦ ∫ x in Set.Icc (-R) R,
        |uSeq (ψDiag j) (dyadicTime rk) x - w rk x|) atTop (𝓝 0) := by
      have h0 : ∫ x in Set.Icc (-R) R, |w rk x - w rk x| = 0 := by simp
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M) ?_
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_ ?_
      · intro j
        exact (measurable_norm.comp
          (((huSeq_meas (ψDiag j)).comp (measurable_const.prodMk measurable_id)).sub
           (hw_meas rk))).aestronglyMeasurable
      · intro j
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_abs]
        linarith [abs_sub (uSeq (ψDiag j) (dyadicTime rk) x) (w rk x),
          huSeq_bd (ψDiag j) (dyadicTime rk) x, hw_bd rk x]
      · filter_upwards with x
        exact ((hw_tendsto rk x).sub_const (w rk x)).abs
    have hev_rk : ∀ᶠ j in atTop,
        ∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) (dyadicTime rk) x - w rk x| < ε / 4 :=
      hdct_rk.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
    have hev_dt : ∀ᶠ j in atTop, (2 * V / lam) * dt (ψDiag j) < ε / 4 := by
      have htend : Tendsto (fun j ↦ (2 * V / lam) * dt (ψDiag j)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hdt_sub_lim
      exact htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
    have hev_all := hstep_rk.and (hev_rk.and hev_dt)
    rw [Filter.eventually_atTop] at hev_all
    obtain ⟨J₀, hJ₀⟩ := hev_all
    refine ⟨J₀, fun j hj ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hJ₀ j hj
    have hint1 : IntegrableOn (fun x ↦ |uSeq (ψDiag j) t x - uSeq (ψDiag j) (dyadicTime rk) x|)
        (Set.Icc (-R) R) volume :=
      IntegrableOn.of_bound isCompact_Icc.measure_lt_top
        (measurable_norm.comp
          (((huSeq_meas (ψDiag j)).comp (measurable_const.prodMk measurable_id)).sub
           ((huSeq_meas (ψDiag j)).comp
             (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
        (2 * M) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          linarith [abs_sub (uSeq (ψDiag j) t x) (uSeq (ψDiag j) (dyadicTime rk) x),
            huSeq_bd (ψDiag j) t x, huSeq_bd (ψDiag j) (dyadicTime rk) x])
    have hint2 : IntegrableOn (fun x ↦ |uSeq (ψDiag j) (dyadicTime rk) x - w rk x|)
        (Set.Icc (-R) R) volume :=
      IntegrableOn.of_bound isCompact_Icc.measure_lt_top
        (measurable_norm.comp
          (((huSeq_meas (ψDiag j)).comp (measurable_const.prodMk measurable_id)).sub
           (hw_meas rk))).aestronglyMeasurable
        (2 * M) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          linarith [abs_sub (uSeq (ψDiag j) (dyadicTime rk) x) (w rk x),
            huSeq_bd (ψDiag j) (dyadicTime rk) x, hw_bd rk x])
    have hint3 : IntegrableOn (fun x ↦ |w rk x - u t x|) (Set.Icc (-R) R) volume :=
      IntegrableOn.of_bound isCompact_Icc.measure_lt_top
        (measurable_norm.comp ((hw_meas rk).sub
          (hu_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
        (2 * M) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          linarith [abs_sub (w rk x) (u t x), hw_bd rk x, hu_bd t x])
    have htri : ∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) t x - u t x| ≤
        (∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) t x - uSeq (ψDiag j) (dyadicTime rk) x|) +
        (∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) (dyadicTime rk) x - w rk x|) +
        (∫ x in Set.Icc (-R) R, |w rk x - u t x|) := by
      have hint12 : IntegrableOn
          (fun x ↦ |uSeq (ψDiag j) t x - uSeq (ψDiag j) (dyadicTime rk) x| +
            |uSeq (ψDiag j) (dyadicTime rk) x - w rk x|)
          (Set.Icc (-R) R) volume := hint1.add hint2
      rw [← integral_add hint1 hint2, ← integral_add hint12 hint3]
      refine setIntegral_mono_on
        (IntegrableOn.of_bound isCompact_Icc.measure_lt_top
          (measurable_norm.comp
            (((huSeq_meas (ψDiag j)).comp (measurable_const.prodMk measurable_id)).sub
             (hu_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
          (2 * M) (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            linarith [abs_sub (uSeq (ψDiag j) t x) (u t x),
              huSeq_bd (ψDiag j) t x, hu_bd t x]))
        (hint12.add hint3) measurableSet_Icc fun x _ ↦ ?_
      have ht1 := abs_sub_le (uSeq (ψDiag j) t x) (uSeq (ψDiag j) (dyadicTime rk) x) (u t x)
      have ht2 := abs_sub_le (uSeq (ψDiag j) (dyadicTime rk) x) (w rk x) (u t x)
      linarith
    have hdiff_rk : |t - dyadicTime rk| ≤ (1 / 2 : ℝ) ^ k := by
      rw [abs_of_nonneg (sub_nonneg.mpr (dyadicTime_dyadicIndex_le ht k))]
      exact sub_dyadicTime_dyadicIndex_le ht k
    have h1' : ∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) t x - uSeq (ψDiag j) (dyadicTime rk) x| ≤
        (2 * V / lam) * (1 / 2 : ℝ) ^ k + (2 * V / lam) * dt (ψDiag j) := by
      calc
        ∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) t x - uSeq (ψDiag j) (dyadicTime rk) x|
          ≤ (2 * V / lam) * (|t - dyadicTime rk| + dt (ψDiag j)) := h1
        _ ≤ (2 * V / lam) * ((1 / 2 : ℝ) ^ k + dt (ψDiag j)) :=
            mul_le_mul_of_nonneg_left (by linarith) hVlam0
        _ = (2 * V / lam) * (1 / 2 : ℝ) ^ k + (2 * V / lam) * dt (ψDiag j) := by ring
    have h3' := hu_dyadic_l1 ht hR k
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
    have hsum_hk : (2 * V / lam) * (1 / 2 : ℝ) ^ k + (2 * V / lam) * (1 / 2 : ℝ) ^ k =
        (4 * V / lam) * (1 / 2 : ℝ) ^ k := by ring
    linarith
  -- Step 5: L^1 time-continuity of u and initial trace u 0 =ᵐ u₀
  have hu_time_lip : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → ∀ R : ℝ, 0 < R →
      ∫ x in Set.Icc (-R) R, |u t₂ x - u t₁ x| ≤ (2 * V / lam) * |t₂ - t₁| := by
    intro t₁ t₂ ht₁ ht₂ R hR
    have hstep := hstep_time_bound t₁ t₂ ht₁ ht₂ R hR
    rw [Filter.eventually_atTop] at hstep
    obtain ⟨j₀, hj₀⟩ := hstep
    have hlim_lhs : Tendsto (fun j ↦ ∫ x in Set.Icc (-R) R,
        |uSeq (ψDiag j) t₂ x - uSeq (ψDiag j) t₁ x|)
        atTop (𝓝 (∫ x in Set.Icc (-R) R, |u t₂ x - u t₁ x|)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hc1 := (Metric.tendsto_atTop.mp (hconv_slice t₁ ht₁ R hR)) (ε / 2) (by linarith)
      have hc2 := (Metric.tendsto_atTop.mp (hconv_slice t₂ ht₂ R hR)) (ε / 2) (by linarith)
      obtain ⟨J₁, hJ₁⟩ := hc1
      obtain ⟨J₂, hJ₂⟩ := hc2
      refine ⟨max J₁ J₂, fun j hj ↦ ?_⟩
      have h1 := hJ₁ j (le_of_max_le_left hj)
      have h2 := hJ₂ j (le_of_max_le_right hj)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)] at h1 h2
      have hint_a : IntegrableOn (fun x ↦ |uSeq (ψDiag j) t₂ x - uSeq (ψDiag j) t₁ x|)
          (Set.Icc (-R) R) volume :=
        IntegrableOn.of_bound isCompact_Icc.measure_lt_top
          (measurable_norm.comp
            (((huSeq_meas (ψDiag j)).comp (measurable_const.prodMk measurable_id)).sub
             ((huSeq_meas (ψDiag j)).comp
               (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
          (2 * M) (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            linarith [abs_sub (uSeq (ψDiag j) t₂ x) (uSeq (ψDiag j) t₁ x),
              huSeq_bd (ψDiag j) t₂ x, huSeq_bd (ψDiag j) t₁ x])
      have hint_b : IntegrableOn (fun x ↦ |u t₂ x - u t₁ x|) (Set.Icc (-R) R) volume :=
        IntegrableOn.of_bound isCompact_Icc.measure_lt_top
          (measurable_norm.comp
            ((hu_meas.comp (measurable_const.prodMk measurable_id)).sub
             (hu_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
          (2 * M) (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            linarith [abs_sub (u t₂ x) (u t₁ x), hu_bd t₂ x, hu_bd t₁ x])
      have hint_d2 : IntegrableOn (fun x ↦ |uSeq (ψDiag j) t₂ x - u t₂ x|)
          (Set.Icc (-R) R) volume :=
        IntegrableOn.of_bound isCompact_Icc.measure_lt_top
          (measurable_norm.comp
            (((huSeq_meas (ψDiag j)).comp (measurable_const.prodMk measurable_id)).sub
             (hu_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
          (2 * M) (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            linarith [abs_sub (uSeq (ψDiag j) t₂ x) (u t₂ x),
              huSeq_bd (ψDiag j) t₂ x, hu_bd t₂ x])
      have hint_d1 : IntegrableOn (fun x ↦ |uSeq (ψDiag j) t₁ x - u t₁ x|)
          (Set.Icc (-R) R) volume :=
        IntegrableOn.of_bound isCompact_Icc.measure_lt_top
          (measurable_norm.comp
            (((huSeq_meas (ψDiag j)).comp (measurable_const.prodMk measurable_id)).sub
             (hu_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
          (2 * M) (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            linarith [abs_sub (uSeq (ψDiag j) t₁ x) (u t₁ x),
              huSeq_bd (ψDiag j) t₁ x, hu_bd t₁ x])
      have hdiff_le :
          |(∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) t₂ x - uSeq (ψDiag j) t₁ x|) -
            (∫ x in Set.Icc (-R) R, |u t₂ x - u t₁ x|)| ≤
          (∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) t₂ x - u t₂ x|) +
            (∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) t₁ x - u t₁ x|) := by
        rw [← integral_sub hint_a hint_b, ← integral_add hint_d2 hint_d1, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on (hint_a.sub hint_b).norm (hint_d2.add hint_d1)
          measurableSet_Icc fun x _ ↦ ?_
        rw [Real.norm_eq_abs, abs_le]
        have h1 : |uSeq (ψDiag j) t₂ x - uSeq (ψDiag j) t₁ x| ≤
            |uSeq (ψDiag j) t₂ x - u t₂ x| + |u t₂ x - u t₁ x| +
              |uSeq (ψDiag j) t₁ x - u t₁ x| := by
          have ht1 := abs_sub_le (uSeq (ψDiag j) t₂ x) (u t₂ x) (uSeq (ψDiag j) t₁ x)
          have ht2 := abs_sub_le (u t₂ x) (u t₁ x) (uSeq (ψDiag j) t₁ x)
          rw [abs_sub_comm (u t₁ x) (uSeq (ψDiag j) t₁ x)] at ht2
          linarith
        have h2 : |u t₂ x - u t₁ x| ≤
            |uSeq (ψDiag j) t₂ x - u t₂ x| + |uSeq (ψDiag j) t₂ x - uSeq (ψDiag j) t₁ x| +
              |uSeq (ψDiag j) t₁ x - u t₁ x| := by
          have ht3 := abs_sub_le (u t₂ x) (uSeq (ψDiag j) t₂ x) (u t₁ x)
          have ht4 := abs_sub_le (uSeq (ψDiag j) t₂ x) (uSeq (ψDiag j) t₁ x) (u t₁ x)
          rw [abs_sub_comm (u t₂ x) (uSeq (ψDiag j) t₂ x)] at ht3
          linarith
        exact ⟨by linarith, by linarith⟩
      rw [Real.dist_eq]
      linarith
    have hlim_rhs : Tendsto (fun j ↦ (2 * V / lam) * (|t₂ - t₁| + dt (ψDiag j)))
        atTop (𝓝 ((2 * V / lam) * |t₂ - t₁|)) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add hdt_sub_lim)
    exact le_of_tendsto_of_tendsto'
      (hlim_lhs.comp (tendsto_add_atTop_nat j₀)) (hlim_rhs.comp (tendsto_add_atTop_nat j₀))
      fun j ↦ hj₀ (j + j₀) (Nat.le_add_left j₀ j)
  have hu_init_ae : u 0 =ᵐ[volume] u₀ := by
    have hIcc : ∀ k : ℕ,
        u 0 =ᵐ[volume.restrict (Set.Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ))] u₀ := by
      intro k
      let R : ℝ := (k + 1 : ℕ)
      have hR : 0 < R := by positivity
      have hlim1 := hconv_slice 0 le_rfl R hR
      have hlim2 := (hu₀_lim R hR).comp hψDiag_mono.tendsto_atTop
      have hint_u : IntegrableOn (u 0) (Set.Icc (-R) R) volume :=
        IntegrableOn.of_bound isCompact_Icc.measure_lt_top
          (hu_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
          (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hu_bd 0 x)
      have hint_u₀ : IntegrableOn u₀ (Set.Icc (-R) R) volume :=
        hu₀_loc.integrableOn_isCompact isCompact_Icc
      have hint_diff : IntegrableOn (fun x ↦ |u 0 x - u₀ x|) (Set.Icc (-R) R) volume :=
        (hint_u.sub hint_u₀).norm
      have hle_sum : ∀ j : ℕ,
          ∫ x in Set.Icc (-R) R, |u 0 x - u₀ x| ≤
            (∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) 0 x - u 0 x|) +
            (∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) 0 x - u₀ x|) := by
        intro j
        have hint_seq : IntegrableOn (uSeq (ψDiag j) 0) (Set.Icc (-R) R) volume :=
          IntegrableOn.of_bound isCompact_Icc.measure_lt_top
            ((huSeq_meas (ψDiag j)).comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs]; exact huSeq_bd (ψDiag j) 0 x)
        have h1 : IntegrableOn (fun x ↦ |uSeq (ψDiag j) 0 x - u 0 x|)
            (Set.Icc (-R) R) volume := (hint_seq.sub hint_u).norm
        have h2 : IntegrableOn (fun x ↦ |uSeq (ψDiag j) 0 x - u₀ x|)
            (Set.Icc (-R) R) volume := (hint_seq.sub hint_u₀).norm
        rw [← integral_add h1 h2]
        refine setIntegral_mono_on hint_diff (h1.add h2) measurableSet_Icc fun x _ ↦ ?_
        have htri := abs_sub_le (u 0 x) (uSeq (ψDiag j) 0 x) (u₀ x)
        rw [abs_sub_comm (u 0 x) (uSeq (ψDiag j) 0 x)] at htri
        exact htri
      have hzero_le : ∫ x in Set.Icc (-R) R, |u 0 x - u₀ x| ≤ 0 := by
        have hsum_lim : Tendsto (fun j ↦
            (∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) 0 x - u 0 x|) +
            (∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) 0 x - u₀ x|)) atTop (𝓝 0) := by
          simpa using hlim1.add hlim2
        exact ge_of_tendsto hsum_lim (Eventually.of_forall hle_sum)
      have hzero : ∫ x in Set.Icc (-R) R, |u 0 x - u₀ x| = 0 :=
        le_antisymm hzero_le (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
      have hae0 : (fun x ↦ |u 0 x - u₀ x|) =ᵐ[volume.restrict (Set.Icc (-R) R)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
          hint_diff).mp hzero
      filter_upwards [hae0] with x hx
      exact sub_eq_zero.mp (abs_eq_zero.mp hx)
    have hunion :
        (⋃ k : ℕ, Set.Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_gt |x|
      refine ⟨k, ?_, ?_⟩ <;>
        (push_cast; linarith [abs_le.mp (le_of_lt hk), neg_abs_le x, le_abs_self x])
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← hunion]
    exact (ae_restrict_iUnion_iff _ _).mpr hIcc
  -- Step 6: Extract a diagonal subsequence converging a.e. on (0, ∞) × ℝ
  let box : ℕ → Set (ℝ × ℝ) := fun K ↦
    Set.Ioc (0 : ℝ) ((K + 1 : ℕ) : ℝ) ×ˢ Set.Icc (-((K + 1 : ℕ) : ℝ)) ((K + 1 : ℕ) : ℝ)
  have hbox_l1 : ∀ K : ℕ,
      Tendsto (fun j ↦ ∫ p in box K, |uSeq (ψDiag j) p.1 p.2 - u p.1 p.2|) atTop (𝓝 0) := by
    intro K
    let R : ℝ := (K + 1 : ℕ)
    have hR : 0 < R := by positivity
    have hprod_eq : ∀ j : ℕ,
        ∫ p in box K, |uSeq (ψDiag j) p.1 p.2 - u p.1 p.2| =
        ∫ t in Set.Ioc (0 : ℝ) R, ∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) t x - u t x| := by
      intro j
      have hvol_box : volume (box K) < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Ioc_lt_top isCompact_Icc.measure_lt_top
      have hint_box : IntegrableOn (fun p : ℝ × ℝ ↦ |uSeq (ψDiag j) p.1 p.2 - u p.1 p.2|)
          (box K) volume :=
        IntegrableOn.of_bound hvol_box
          (measurable_norm.comp ((huSeq_meas (ψDiag j)).sub hu_meas)).aestronglyMeasurable
          (2 * M) (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            linarith [abs_sub (uSeq (ψDiag j) p.1 p.2) (u p.1 p.2),
              huSeq_bd (ψDiag j) p.1 p.2, hu_bd p.1 p.2])
      simpa [box, R, Measure.volume_eq_prod] using
        (setIntegral_prod (f := fun p : ℝ × ℝ ↦ |uSeq (ψDiag j) p.1 p.2 - u p.1 p.2|)
          (μ := volume) (ν := volume) (s := Set.Ioc (0 : ℝ) R) (t := Set.Icc (-R) R)
          (by simpa [box, R, Measure.volume_eq_prod] using hint_box))
    simp_rw [hprod_eq]
    have hlim_zero : Tendsto (fun j ↦ ∫ t in Set.Ioc (0 : ℝ) R,
        ∫ x in Set.Icc (-R) R, |uSeq (ψDiag j) t x - u t x|)
        atTop (𝓝 (∫ _t in Set.Ioc (0 : ℝ) R, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * R) * (2 * M)) ?_
        (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
      · intro j
        have hsm : StronglyMeasurable
            (Function.uncurry fun t x ↦ |uSeq (ψDiag j) t x - u t x|) :=
          (measurable_norm.comp ((huSeq_meas (ψDiag j)).sub hu_meas)).stronglyMeasurable
        exact hsm.integral_prod_right.aestronglyMeasurable
      · intro j
        filter_upwards with t
        rw [Real.norm_eq_abs,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
        have hle := setIntegral_mono_on
          (IntegrableOn.of_bound isCompact_Icc.measure_lt_top
            (measurable_norm.comp
              (((huSeq_meas (ψDiag j)).comp (measurable_const.prodMk measurable_id)).sub
               (hu_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
            (2 * M) (Eventually.of_forall fun x ↦ by
              dsimp only [Function.comp_apply, Pi.sub_apply, Function.uncurry, id_eq]
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
              linarith [abs_sub (uSeq (ψDiag j) t x) (u t x),
                huSeq_bd (ψDiag j) t x, hu_bd t x]))
          (show IntegrableOn (fun _ : ℝ ↦ 2 * M) (Set.Icc (-R) R) volume from
            integrableOn_const isCompact_Icc.measure_lt_top.ne)
          measurableSet_Icc fun x _ ↦
            (abs_sub (uSeq (ψDiag j) t x) (u t x)).trans
              (by linarith [huSeq_bd (ψDiag j) t x, hu_bd t x])
        refine hle.trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
        have h2R : 0 ≤ R - -R := by linarith
        rw [ENNReal.toReal_ofReal h2R]
        ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hconv_slice t ht.1.le R hR
    simpa using hlim_zero
  have hbox_meas : ∀ K : ℕ,
      TendstoInMeasure (volume.restrict (box K))
        (fun j p ↦ uSeq (ψDiag j) p.1 p.2) atTop (Function.uncurry u) := by
    intro K
    refine tendstoInMeasure_of_ne_top fun ε hε hε_top ↦ ?_
    have hvol_box : volume (box K) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top isCompact_Icc.measure_lt_top
    have hle : ∀ j : ℕ,
        (volume.restrict (box K)) {p | ε ≤ edist (uSeq (ψDiag j) p.1 p.2) (u p.1 p.2)} ≤
          ENNReal.ofReal (∫ p in box K, |uSeq (ψDiag j) p.1 p.2 - u p.1 p.2|) / ε := by
      intro j
      have hmeas_g : AEMeasurable
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal |uSeq (ψDiag j) p.1 p.2 - u p.1 p.2|)
          (volume.restrict (box K)) :=
        (ENNReal.measurable_ofReal.comp
          (measurable_norm.comp ((huSeq_meas (ψDiag j)).sub hu_meas))).aemeasurable
      have hmarkov := mul_meas_ge_le_lintegral₀ hmeas_g ε
      have hset_eq : {p : ℝ × ℝ | ε ≤ edist (uSeq (ψDiag j) p.1 p.2) (u p.1 p.2)} =
          {p : ℝ × ℝ | ε ≤ ENNReal.ofReal |uSeq (ψDiag j) p.1 p.2 - u p.1 p.2|} := by
        ext p; simp [edist_dist, Real.dist_eq]
      rw [hset_eq]
      have hint_box : IntegrableOn (fun p : ℝ × ℝ ↦ |uSeq (ψDiag j) p.1 p.2 - u p.1 p.2|)
          (box K) volume :=
        IntegrableOn.of_bound hvol_box
          (measurable_norm.comp ((huSeq_meas (ψDiag j)).sub hu_meas)).aestronglyMeasurable
          (2 * M) (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            linarith [abs_sub (uSeq (ψDiag j) p.1 p.2) (u p.1 p.2),
              huSeq_bd (ψDiag j) p.1 p.2, hu_bd p.1 p.2])
      rw [← ofReal_integral_eq_lintegral_ofReal hint_box
        (Eventually.of_forall fun _ ↦ abs_nonneg _)] at hmarkov
      exact (ENNReal.le_div_iff_mul_le (Or.inl hε.ne') (Or.inl hε_top)).mpr
        (by rwa [mul_comm])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hle
    have hlim_num : Tendsto (fun j ↦ ENNReal.ofReal
        (∫ p in box K, |uSeq (ψDiag j) p.1 p.2 - u p.1 p.2|)) atTop (𝓝 0) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hbox_l1 K)
      rw [ENNReal.ofReal_zero] at h
      exact h
    have hlim_div : Tendsto (fun j ↦ ENNReal.ofReal
        (∫ p in box K, |uSeq (ψDiag j) p.1 p.2 - u p.1 p.2|) / ε) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.mul_const hlim_num (Or.inr (ENNReal.inv_ne_top.mpr hε.ne'))
      simp only [zero_mul] at h
      exact h.congr fun j ↦ (div_eq_mul_inv _ _).symm
    exact hlim_div
  have hae_step : ∀ (K : ℕ) (ψ' : ℕ → ℕ), StrictMono ψ' →
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (box K)),
          Tendsto (fun j ↦ uSeq (ψDiag ((ψ' ∘ ns) j)) p.1 p.2) atTop (𝓝 (u p.1 p.2)) := by
    intro K ψ' hψ'
    have htm : TendstoInMeasure (volume.restrict (box K))
        (fun j p ↦ uSeq (ψDiag (ψ' j)) p.1 p.2) atTop (Function.uncurry u) := fun ε hε ↦
      (hbox_meas K ε hε).comp hψ'.tendsto_atTop
    exact htm.exists_seq_tendsto_ae
  let stepAE : ℕ → (ℕ → ℕ) → (ℕ → ℕ) := fun K ψ' ↦
    if h : StrictMono ψ' then ψ' ∘ (hae_step K ψ' h).choose else ψ'
  have hstepAE_spec : ∀ K ψ', StrictMono ψ' →
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ stepAE K ψ' = ψ' ∘ ns := fun K ψ' hψ' ↦
    ⟨(hae_step K ψ' hψ').choose, (hae_step K ψ' hψ').choose_spec.1,
      by simp only [stepAE, dite_eq_left, hψ']⟩
  let θDiag : ℕ → ℕ := fun j ↦ nestedSubseq stepAE j j
  have hθDiag_mono : StrictMono θDiag := diag_strictMono hstepAE_spec
  have hae_box : ∀ K : ℕ, ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (box K)),
      Tendsto (fun j ↦ uSeq (ψDiag (θDiag j)) p.1 p.2) atTop (𝓝 (u p.1 p.2)) := by
    intro K
    have hK : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (box K)),
        Tendsto (fun j ↦ uSeq (ψDiag (nestedSubseq stepAE (K + 1) j)) p.1 p.2)
          atTop (𝓝 (u p.1 p.2)) := by
      have hsm := nestedSubseq_strictMono hstepAE_spec K
      have hspec := (hae_step K (nestedSubseq stepAE K) hsm).choose_spec.2
      simpa [nestedSubseq, stepAE, hsm] using hspec
    obtain ⟨ρ, hρ_mono, hρ_eq⟩ := diag_tail_factors hstepAE_spec (K + 1)
    filter_upwards [hK] with p hp
    have htail : Tendsto (fun j ↦ uSeq (ψDiag (θDiag (j + (K + 1)))) p.1 p.2)
        atTop (𝓝 (u p.1 p.2)) := by
      have hc := hp.comp hρ_mono.tendsto_atTop
      exact hc.congr fun j ↦ by
        simp only [Function.comp_apply, θDiag, Nat.add_comm j (K + 1), hρ_eq j]
    exact (tendsto_add_atTop_iff_nat (K + 1)).mp htail
  have hae_st : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)),
      Tendsto (fun j ↦ uSeq (ψDiag (θDiag j)) p.1 p.2) atTop (𝓝 (u p.1 p.2)) := by
    have hunion_st : (⋃ K : ℕ, box K) = Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
      ext ⟨t, x⟩
      simp only [box, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioc, Set.mem_Icc, Set.mem_Ioi,
        Set.mem_univ, and_true]
      constructor
      · rintro ⟨K, ⟨ht, _⟩, _⟩; exact ht
      · intro ht
        obtain ⟨K, hK⟩ := exists_nat_gt (max t |x|)
        refine ⟨K, ⟨ht, ?_⟩, ?_, ?_⟩
        · push_cast; linarith [le_max_left t |x|]
        · push_cast; linarith [le_max_right t |x|, neg_abs_le x]
        · push_cast; linarith [le_max_right t |x|, le_abs_self x]
    rw [← hunion_st]
    exact (ae_restrict_iUnion_iff _ _).mpr hae_box
  refine ⟨ψDiag ∘ θDiag, u, hψDiag_mono.comp hθDiag_mono, hu_meas, hu_bd, hae_st, ?_,
    hu_time_lip, hu_init_ae⟩
  intro t ht R hR
  exact (hconv_slice t ht R hR).comp hθDiag_mono.tendsto_atTop

end SpaceTimeHellyCompactness

end Papers.arxiv_2604_06947
