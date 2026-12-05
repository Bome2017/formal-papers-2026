module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Basic
public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.BranchMonotonicity

import Papers.arxiv_2609_26058.PolygonCriterion
import Papers.arxiv_2609_26058.ReturnArithmetic
import Papers.arxiv_2609_26058.ModulusBound
import Papers.arxiv_2609_26058.StochasticRealization
import Papers.arxiv_2609_26058.FareyRefinement
import Papers.arxiv_2609_26058.ProductReduction
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Karpelevič Boundary Theorem (`thm:karpelevic`, `eq:main-ito`)

Completion of the main theorem of *A proof of the Karpelevič theorem via invariant polygons*
(`arXiv:2609.26058`), combining `PolygonCriterion`, `ProductReduction`, `ModulusBound`,
`BranchMonotonicity`, `StochasticRealization`, and `FareyRefinement`:

* `radialMax_eq_candidateModulus` and `radialMax_eq_candidateModulus_abs`: identification of the
  Karpelevič radial maximum $R_n(\theta)$ with $K_n(|\theta|)$ for all $n \ge 4$ and
  $\theta \in [-\pi, \pi]$.
* `karpelevicSet_eq_polar` and `karpelevicSet_star_convex_frontier`: polar star-convex
  description $\Theta_n = \{r e^{i\theta} : -\pi \le \theta \le \pi,\ 0 \le r \le K_n(|\theta|)\}$
  as the union of segments from $0$ to its boundary.
* `frontier_karpelevicSet_eq_boundary_curve`: exact boundary characterization
  $\partial \Theta_n = \{K_n(|\theta|) e^{i\theta} : -\pi \le \theta \le \pi\}$.
* `karpelevic_boundary_theorem` (`thm:karpelevic`, `eq:main-ito`): full boundary description by
  Farey arcs in both orientations (`0 \le \beta \le 1` and trigonometric radial equation),
  conjugation symmetry, unit-circle roots of unity, and low-order regions $\Theta_1, \Theta_2,
  \Theta_3$ including $R_3(\theta) \to 1/2$ as $\theta \uparrow \pi$ and $[-1, -1/2]$.
* `karpelevic_nonvacuity_witness`: explicit $8 \times 8$ non-vacuity witness at `N = 8` via
  `eight_state_example`.
* `extremalPolygonSpec_nonvacuity_witness`: unconditional non-vacuity witness inhabiting
  `ExtremalPolygonSpec N ζ` for some `4 ≤ N ≤ 8`.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

public section

open scoped ComplexConjugate Topology
open Matrix

namespace Papers.arxiv_2609_26058

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Helper Lemmas on Rational Endpoints and Angles -/

private lemma rat_num_den_of_coprime {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p.natAbs q) :
    ((p : ℚ) / (q : ℚ)).num = p ∧ ((p : ℚ) / (q : ℚ)).den = q := by
  have hcopZ : IsCoprime p (q : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop)
  have hq_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  exact ⟨by simpa using Rat.num_div_eq_of_isCoprime hq_pos hcopZ,
    by simpa using Rat.den_div_eq_of_isCoprime hq_pos hcopZ⟩

private lemma one_sub_den_eq_self' (q : ℚ) : (1 - q).den = q.den := by
  rw [show (1 : ℚ) - q = -q + (1 : ℤ) by push_cast; ring, Rat.add_intCast_den, Rat.neg_den]

private lemma exp_arg_eq_of_Ioo {θ₁ θ₂ : ℝ}
    (h1 : θ₁ ∈ Set.Ioo 0 (2 * Real.pi)) (h2 : θ₂ ∈ Set.Ioo 0 (2 * Real.pi))
    (hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I)) :
    θ₁ = θ₂ := by
  have heq : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have him : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at h
    simpa [mul_assoc] using h
  have hpi := Real.pi_pos
  have hk_lt : (k : ℝ) < 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hkZ : k = 0 := by
    have hk_ltZ : k < 1 := by exact_mod_cast hk_lt
    have hk_gtZ : -1 < k := by exact_mod_cast hk_gt
    omega
  subst hkZ; simp at him; linarith

private lemma three_le_ncard_of_nonempty_interior {P : Set ℂ}
    (hpoly : Convex.IsPolytope P) (hint : (interior P).Nonempty) :
    3 ≤ (P.extremePoints ℝ).ncard := by
  obtain ⟨poly, hsp, _, _, _⟩ := exists_isStrictlyPosConvex_polygon_of_isPolytope hpoly hint rfl
  exact hsp.three_le

private lemma nontrivial_of_nonempty_interior {P : Set ℂ} (hint : (interior P).Nonempty) :
    P.Nontrivial := by
  obtain ⟨c, hc⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hc)
  refine ⟨c, interior_subset hc, c + ((r / 2 : ℝ) : ℂ), interior_subset (hball ?_), ?_⟩
  · rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  · intro h
    have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination -h
    have hr0 := congrArg Complex.re h0
    simp at hr0
    linarith

/-! ### Identification of $R_n(\theta) = K_n(|\theta|)$ for $n \ge 4$ -/

/-- For every order $n \ge 4$ and angle $\theta \in [0, \pi]$, the Karpelevič radial maximum
`radialMax n θ` equals the candidate boundary modulus `candidateModulus n θ`. -/
theorem radialMax_eq_candidateModulus {n : ℕ} (hn : 4 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) : radialMax n θ = candidateModulus n θ := by
  have hpi := Real.pi_pos
  have h2pi := Real.two_pi_pos
  have hK_le : candidateModulus n θ ≤ radialMax n θ :=
    candidateModulus_le_radialMax hn hθ
  set x : ℝ := θ / (2 * Real.pi)
  have hx0 : 0 ≤ x := div_nonneg hθ.1 h2pi.le
  have hx1 : x ≤ 1 / 2 := by rw [div_le_div_iff₀ h2pi (by norm_num)]; linarith [hθ.2]
  by_cases hmem : ∃ r ∈ fareyPos n, (r : ℝ) = x
  · rcases hmem with ⟨r, hr, hrx⟩
    rw [candidateModulus_eq_one_of_mem hθ.1 hθ.2 hr hrx]
    refine le_antisymm (radialMax_le_one n θ) ?_
    rw [← candidateModulus_eq_one_of_mem hθ.1 hθ.2 hr hrx]
    exact hK_le
  · push Not at hmem
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 fun h ↦
      hmem 0 (zero_mem_fareyPos (by omega)) (by dsimp [x]; simp [← h])
    have hθ_lt_pi : θ < Real.pi := lt_of_le_of_ne hθ.2 fun h ↦
      hmem (1 / 2) (one_half_mem_fareyPos (by omega))
        (by dsimp [x]; rw [h]; push_cast; field_simp [hpi.ne'])
    set R := radialMax n θ
    set z : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hK_pos : 0 < candidateModulus n θ := candidateModulus_pos (by omega) hθ
    have hR_pos : 0 < R := lt_of_lt_of_le hK_pos hK_le
    have hz_mem : z ∈ karpelevicSet n := radialMax_mul_exp_mem_karpelevicSet (by omega) θ
    have hz_norm : ‖z‖ = R := by
      simp [z, Complex.norm_exp_ofReal_mul_I, Real.norm_of_nonneg hR_pos.le]
    have hz_lt_one : ‖z‖ < 1 := by
      rw [hz_norm]
      refine lt_of_le_of_ne (radialMax_le_one n θ) fun hR1 ↦ ?_
      have hnorm1 : ‖z‖ = 1 := by rw [hz_norm, hR1]
      obtain ⟨l, hl1, hln, hzl⟩ :=
        (mem_karpelevicSet_of_norm_eq_one_iff (by omega) hnorm1).mp hz_mem
      have hexp1 : Complex.exp (((l : ℝ) * θ : ℝ) * Complex.I) = 1 := by
        have hpow : z ^ l = Complex.exp (((l : ℝ) * θ : ℝ) * Complex.I) := by
          dsimp only [z]
          rw [hR1, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        rwa [← hpow]
      rw [Complex.exp_eq_one_iff] at hexp1
      obtain ⟨a, ha⟩ := hexp1
      have him : (l : ℝ) * θ = (a : ℝ) * (2 * Real.pi) := by
        have h := congrArg Complex.im ha
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at h
        simpa [mul_assoc] using h
      have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
      have hx_rat : (((a : ℚ) / (l : ℚ) : ℚ) : ℝ) = x := by
        push_cast; dsimp only [x]
        field_simp [h2pi.ne', hl_pos.ne']
        linarith
      have hq_nn : (0 : ℚ) ≤ (a : ℚ) / (l : ℚ) := by
        exact_mod_cast (hx_rat.symm ▸ hx0 : 0 ≤ (((a : ℚ) / (l : ℚ) : ℚ) : ℝ))
      have hq_half : (a : ℚ) / (l : ℚ) ≤ 1 / 2 := by
        have h1 : (((a : ℚ) / (l : ℚ) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
          rw [hx_rat]; norm_num; exact hx1
        exact_mod_cast h1
      have hden_le : ((a : ℚ) / (l : ℚ)).den ≤ n := by
        have hd : ((a : ℚ) / (l : ℚ)).den ∣ l :=
          Int.ofNat_dvd.mp (by simpa [Rat.divInt_eq_div] using Rat.den_dvd a (l : ℤ))
        exact (Nat.le_of_dvd hl1 hd).trans hln
      exact hmem ((a : ℚ) / (l : ℚ))
        (mem_fareyPos_iff.mpr ⟨Rat.mem_fareyFinset.mpr
          ⟨⟨hq_nn, hq_half.trans (by norm_num)⟩, hden_le⟩, hq_half⟩) hx_rat
    have hz_im : z.im ≠ 0 := by
      have him : z.im = R * Real.sin θ := by
        simp [z, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
      rw [him]
      exact (mul_pos hR_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi)).ne'
    classical
    have hex : ∃ m, z ∈ karpelevicSet m := ⟨n, hz_mem⟩
    let k : ℕ := Nat.find hex
    have hk_mem : z ∈ karpelevicSet k := Nat.find_spec hex
    have hkn : k ≤ n := Nat.find_le hz_mem
    have hk_min : ∀ m < k, z ∉ karpelevicSet m := fun m hm ↦ Nat.find_min hex hm
    have hk3 : 3 ≤ k := by
      by_contra hlt
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with hk0 | hk1 | hk2
      · rw [hk0, karpelevicSet_zero] at hk_mem; exact hk_mem
      · rw [hk1, karpelevicSet_one, Set.mem_singleton_iff] at hk_mem
        exact hz_im (by simp [hk_mem])
      · rw [hk2, karpelevicSet_two] at hk_mem
        exact hz_im hk_mem.1
    have hRk_eq : radialMax k θ = R := by
      refine le_antisymm ?_ ?_
      · rw [radialMax_def]
        refine Real.sSup_le ?_ hR_pos.le
        rintro r ⟨hr0, hrm⟩
        exact (mem_karpelevicSet_iff_le_radialMax (by omega) hr0 θ).mp (karpelevicSet_mono hkn hrm)
      · exact (mem_karpelevicSet_iff_le_radialMax (by omega) hR_pos.le θ).mp hk_mem
    by_cases hk_eq3 : k = 3
    · have hR3 : R ≤ candidateModulus 4 θ := by
        rw [← hRk_eq, hk_eq3]
        exact radialMax_three_le_candidateModulus_four hθ
      have h4n : candidateModulus 4 θ ≤ candidateModulus n θ :=
        candidateModulus_le_of_le (by omega) hn hθ
      exact le_antisymm (hR3.trans h4n) hK_le
    · have hk4 : 4 ≤ k := by omega
      have : NeZero k := ⟨by omega⟩
      have hext : ExtremalPolygonSpec k z := by
        refine ⟨hz_im, by rwa [hz_norm], hz_lt_one, ?_, ?_, ?_⟩
        · obtain ⟨P, hnt, hpoly, hinv, hcard⟩ :=
            (mem_karpelevicSet_iff_exists_polytope (by omega : 2 ≤ k)).mp hk_mem
          have h0_int := zero_mem_interior_of_nonreal_polytope hz_im
            (by rwa [hz_norm]) hz_lt_one.le hnt hpoly hinv
          have hint : (interior P).Nonempty := ⟨0, h0_int⟩
          have h3le := three_le_ncard_of_nonempty_interior hpoly hint
          have hkeq : (P.extremePoints ℝ).ncard = k := by
            refine le_antisymm hcard ?_
            by_contra hlt; rw [not_le] at hlt
            exact hk_min _ hlt
              ((mem_karpelevicSet_iff_exists_polytope
                (by omega : 2 ≤ (P.extremePoints ℝ).ncard)).mpr
                ⟨P, hnt, hpoly, hinv, le_rfl⟩)
          exact ⟨P, hpoly, hint, hinv, hkeq⟩
        · intro P hpoly hint hinv
          have h3le := three_le_ncard_of_nonempty_interior hpoly hint
          by_contra hlt; rw [not_le] at hlt
          exact hk_min _ hlt
            ((mem_karpelevicSet_iff_exists_polytope
              (by omega : 2 ≤ (P.extremePoints ℝ).ncard)).mpr
              ⟨P, nontrivial_of_nonempty_interior hint, hpoly, hinv, le_rfl⟩)
        · intro t ht P hnt hpoly hinv
          by_contra hle; rw [not_lt] at hle
          have htz_mem : ((t : ℂ) * z) ∈ karpelevicSet n :=
            karpelevicSet_mono hkn
              ((mem_karpelevicSet_iff_exists_polytope (by omega : 2 ≤ k)).mpr
                ⟨P, hnt, hpoly, hinv, hle⟩)
          have htz_eq :
              ((t : ℂ) * z) = ((t * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
            dsimp only [z]; push_cast; ring
          rw [htz_eq] at htz_mem
          have htr_le : t * R ≤ R :=
            (mem_karpelevicSet_iff_le_radialMax (by omega)
              (mul_nonneg (by linarith) hR_pos.le) θ).mp htz_mem
          nlinarith
      obtain ⟨ω, ϑ, p, r, q, s, β, hω_or, hϑ_Ioo, hω_pol, hq_pos, hqs, hs_le, hsum_lt,
        _, _, _, _, hcop_p, hcop_r, hdet, hcons_full, hϑ_lo, hϑ_hi, hm_pos, hβ_mem,
        hprod, _, _, _, _, hphase, _⟩ := product_reduction hk4 hext
      have hz_pol : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [hz_norm]
      have hcand_eq : candidateModulus k θ =
          candidateRoot q s (arcM k q) (arcA q p ϑ) (arcB (arcM k q) s r ϑ) ∧
          arcA q p ϑ + arcB (arcM k q) s r ϑ < Real.pi := by
        set p_q : ℚ := (p : ℚ) / (q : ℚ)
        set r_s : ℚ := (r : ℚ) / (s : ℚ)
        obtain ⟨hp_num, hq_den⟩ := rat_num_den_of_coprime hq_pos hcop_p
        obtain ⟨hr_num, hs_den⟩ := rat_num_den_of_coprime (lt_trans hq_pos hqs) hcop_r
        have hhalf_mem : (1 / 2 : ℚ) ∈ Rat.fareyFinset k :=
          (mem_fareyPos_iff.mp (one_half_mem_fareyPos (by omega))).1
        rcases hω_or with rfl | hω_conj
        · have hexp_eq : Complex.exp ((ϑ : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
            have hzR : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hz_norm ▸ hR_pos.ne')
            exact mul_left_cancel₀ hzR (hω_pol.symm.trans hz_pol)
          have hϑ_eq : ϑ = θ := exp_arg_eq_of_Ioo hϑ_Ioo ⟨hθ_pos, by linarith⟩ hexp_eq
          have hϑ_x : ϑ / (2 * Real.pi) = x := by rw [hϑ_eq]
          have hx_lt_half : x < 1 / 2 := by
            rw [div_lt_div_iff₀ h2pi (by norm_num)]; linarith
          have hp_lt_half : p_q < 1 / 2 := by
            have : (p_q : ℝ) < ((1 / 2 : ℚ) : ℝ) := by
              dsimp only [p_q]; push_cast; linarith [hϑ_lo, hϑ_x, hx_lt_half]
            exact_mod_cast this
          have hr_le_half : r_s ≤ 1 / 2 := by
            by_contra hgt; rw [not_le] at hgt
            exact hcons_full.not_between hhalf_mem ⟨hp_lt_half, hgt⟩
          have hconsPos : IsConsecutiveFareyPos k p_q r_s :=
            ⟨hcons_full, hp_lt_half.le, hr_le_half⟩
          have hfx : (p_q : ℝ) < x := by simpa [p_q, hϑ_x] using hϑ_lo
          have hxg : x < (r_s : ℝ) := by simpa [r_s, hϑ_x] using hϑ_hi
          have hmod := candidateModulus_eq_of_between (by omega) hconsPos hfx hxg
          have hbud := angle_budget (by omega) hconsPos hfx hxg
          have hor : orientFareyPair p_q r_s x = (p, q, r, s, x) := by
            rw [orientFareyPair_of_le (by rw [hq_den, hs_den]; exact hqs.le),
              hp_num, hq_den, hr_num, hs_den]
          rw [hor] at hmod hbud
          dsimp only at hmod hbud
          rw [show 2 * Real.pi * x = ϑ by rw [← hϑ_x]; field_simp [h2pi.ne']] at hmod hbud
          exact ⟨hmod, hbud.2.2.2.2.2.1⟩
        · have hconj_z :
              conj z = (‖z‖ : ℂ) * Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) := by
            conv_lhs => rw [hz_pol]
            rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
              Complex.conj_I]
            have h1 : (θ : ℂ) * -Complex.I =
                ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I -
                  ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast; ring
            rw [h1, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
          have h2pi_sub_Ioo : (2 * Real.pi - θ) ∈ Set.Ioo 0 (2 * Real.pi) :=
            ⟨by linarith, by linarith⟩
          have hexp_eq : Complex.exp ((ϑ : ℂ) * Complex.I) =
              Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) := by
            have hzR : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hz_norm ▸ hR_pos.ne')
            exact mul_left_cancel₀ hzR (hω_pol.symm.trans (hω_conj.trans hconj_z))
          have hϑ_eq : ϑ = 2 * Real.pi - θ := exp_arg_eq_of_Ioo hϑ_Ioo h2pi_sub_Ioo hexp_eq
          have hϑ_x : ϑ / (2 * Real.pi) = 1 - x := by
            rw [hϑ_eq]; dsimp only [x]; field_simp [h2pi.ne']
          have h_half_lt_1x : (1 / 2 : ℝ) < 1 - x := by
            have : x < 1 / 2 := by rw [div_lt_div_iff₀ h2pi (by norm_num)]; linarith
            linarith
          have hr_gt_half : 1 / 2 < r_s := by
            have : ((1 / 2 : ℚ) : ℝ) < (r_s : ℝ) := by
              dsimp only [r_s]; push_cast; linarith [hϑ_hi, hϑ_x, h_half_lt_1x]
            exact_mod_cast this
          have hp_ge_half : 1 / 2 ≤ p_q := by
            by_contra hlt; rw [not_le] at hlt
            exact hcons_full.not_between hhalf_mem ⟨hlt, hr_gt_half⟩
          have hcons_ref : Rat.IsConsecutiveFarey k (1 - r_s) (1 - p_q) :=
            Rat.isConsecutiveFarey_one_sub_iff.mpr hcons_full
          have hconsPos : IsConsecutiveFareyPos k (1 - r_s) (1 - p_q) :=
            ⟨hcons_ref, by linarith, by linarith⟩
          have hfx : ((1 - r_s : ℚ) : ℝ) < x := by
            dsimp only [r_s]; push_cast; rw [hϑ_x] at hϑ_hi; linarith
          have hxg : x < ((1 - p_q : ℚ) : ℝ) := by
            dsimp only [p_q]; push_cast; rw [hϑ_x] at hϑ_lo; linarith
          have hmod := candidateModulus_eq_of_between (by omega) hconsPos hfx hxg
          have hbud := angle_budget (by omega) hconsPos hfx hxg
          have hden_lt : (1 - p_q).den < (1 - r_s).den := by
            rw [one_sub_den_eq_self', one_sub_den_eq_self', hq_den, hs_den]; exact hqs
          have hor : orientFareyPair (1 - r_s) (1 - p_q) x = (p, q, r, s, 1 - x) := by
            rw [orientFareyPair_of_lt hden_lt, sub_sub_cancel, sub_sub_cancel,
              hp_num, hq_den, hr_num, hs_den]
          rw [hor] at hmod hbud
          dsimp only at hmod hbud
          rw [show 2 * Real.pi * (1 - x) = ϑ by rw [← hϑ_x]; field_simp [h2pi.ne']] at hmod hbud
          exact ⟨hmod, hbud.2.2.2.2.2.1⟩
      have hm_bound := modulus_bound_of_product_phase hq_pos hqs hm_pos hdet
        hϑ_lo hϑ_hi hcand_eq.2 (ρ := ‖z‖) (by rwa [hz_norm]) hz_lt_one
        hω_pol hβ_mem hprod (by push_cast at hphase; exact hphase)
      have hR_le_Kk : R ≤ candidateModulus k θ := by
        rw [hcand_eq.1, ← hz_norm]
        exact hm_bound.2.2
      have hKk_le_Kn : candidateModulus k θ ≤ candidateModulus n θ :=
        candidateModulus_le_of_le hk4 hkn hθ
      exact le_antisymm (hR_le_Kk.trans hKk_le_Kn) hK_le

/-- Symmetry `radialMax n (-θ) = radialMax n θ` by complex conjugation. -/
theorem radialMax_neg (n : ℕ) (θ : ℝ) : radialMax n (-θ) = radialMax n θ := by
  rw [radialMax_def, radialMax_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  have hconj : ((r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) =
      conj ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2; simp [Complex.conj_I]
  rw [hconj, conj_mem_karpelevicSet_iff]

/-- Even extension of `radialMax_eq_candidateModulus` to `[-π, π]`. -/
theorem radialMax_eq_candidateModulus_abs {n : ℕ} (hn : 4 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    radialMax n θ = candidateModulus n |θ| := by
  rcases le_total 0 θ with h0 | h0
  · rw [abs_of_nonneg h0]
    exact radialMax_eq_candidateModulus hn ⟨h0, hθ.2⟩
  · rw [abs_of_nonpos h0, ← radialMax_neg n θ]
    exact radialMax_eq_candidateModulus hn ⟨neg_nonneg.mpr h0, neg_le.mpr hθ.1⟩

/-! ### Polar Region, Star-Convexity, and Boundary Characterization -/

/-- Polar description of $\Theta_n$ for $n \ge 4$:
$\Theta_n = \{r e^{i\theta} : -\pi \le \theta \le \pi,\ 0 \le r \le K_n(|\theta|)\}$. -/
theorem karpelevicSet_eq_polar {n : ℕ} (hn : 4 ≤ n) :
    karpelevicSet n =
      {z : ℂ | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi,
        ∃ r ∈ Set.Icc 0 (candidateModulus n |θ|),
          z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hz
    by_cases hz0 : z = 0
    · subst hz0
      refine ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, 0,
        ⟨le_rfl, candidateModulus_nonneg n |0|⟩, by simp⟩
    · have harg := Complex.arg_mem_Ioc z
      have hle := (mem_karpelevicSet_iff_norm_le_radialMax (by omega) z).mp hz
      rw [radialMax_eq_candidateModulus_abs hn ⟨harg.1.le, harg.2⟩] at hle
      exact ⟨z.arg, ⟨harg.1.le, harg.2⟩, ‖z‖, ⟨norm_nonneg z, hle⟩,
        (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  · rintro ⟨θ, hθ, r, hr, rfl⟩
    rw [mem_karpelevicSet_iff_le_radialMax (by omega) hr.1 θ,
      radialMax_eq_candidateModulus_abs hn hθ]
    exact hr.2

private lemma abs_arg_eq_arccos_re_div_norm {w : ℂ} (hw : w ≠ 0) :
    |w.arg| = Real.arccos (w.re / ‖w‖) := by
  have hcos := Complex.cos_arg hw
  have harg := Complex.arg_mem_Ioc w
  rcases le_total 0 w.arg with h0 | h0
  · rw [abs_of_nonneg h0, ← hcos, Real.arccos_cos h0 harg.2]
  · rw [abs_of_nonpos h0, ← hcos, ← Real.cos_neg w.arg,
      Real.arccos_cos (neg_nonneg.mpr h0) (by linarith [harg.1])]

private lemma candidateModulus_abs_pos {n : ℕ} (hn : 3 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) : 0 < candidateModulus n |θ| :=
  candidateModulus_pos hn ⟨abs_nonneg θ, abs_le.mpr hθ⟩

private lemma exists_pos_min_candidateModulus {n : ℕ} (hn : 4 ≤ n) :
    ∃ m₀ > (0 : ℝ), ∀ θ ∈ Set.Icc 0 Real.pi, m₀ ≤ candidateModulus n θ := by
  have hne : (Set.Icc (0 : ℝ) Real.pi).Nonempty := ⟨0, le_rfl, Real.pi_pos.le⟩
  obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne (continuousOn_candidateModulus hn)
  exact ⟨candidateModulus n θ₀, candidateModulus_pos (by omega) hθ₀, fun θ hθ ↦ hmin hθ⟩

private lemma interior_karpelevicSet_eq {n : ℕ} (hn : 4 ≤ n) :
    interior (karpelevicSet n) =
      {z : ℂ | z = 0 ∨ ‖z‖ < candidateModulus n |z.arg|} := by
  obtain ⟨m₀, hm₀, hm₀_le⟩ := exists_pos_min_candidateModulus hn
  have h0_int : (0 : ℂ) ∈ interior (karpelevicSet n) := by
    refine mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) hm₀) fun w hw ↦ ?_)
    rw [Metric.mem_ball, dist_zero_right] at hw
    have harg := Complex.arg_mem_Ioc w
    rw [mem_karpelevicSet_iff_norm_le_radialMax (by omega) w,
      radialMax_eq_candidateModulus_abs hn ⟨harg.1.le, harg.2⟩]
    exact hw.le.trans (hm₀_le |w.arg| ⟨abs_nonneg _, abs_le.mpr ⟨harg.1.le, harg.2⟩⟩)
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hz
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let δ : ℝ := ε / 2
      have hδ : 0 < δ := by positivity
      let w : ℂ := (((‖z‖ + δ : ℝ) : ℂ) / (‖z‖ : ℂ)) * z
      have hw_mem : w ∈ karpelevicSet n := interior_subset (hball (by
        have hdiff : w - z = ((δ : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) := by
          have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
          dsimp only [w]; push_cast; field_simp [hzC]; ring
        rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hδ.le, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
          div_self hz_pos.ne', mul_one]
        dsimp only [δ]; linarith))
      have hw_eq : w = ((‖z‖ + δ : ℝ) : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) := by
        dsimp only [w]
        have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
        field_simp [hzC]
      rw [hw_eq, mem_karpelevicSet_iff_le_radialMax (by omega) (by positivity) z.arg,
        radialMax_eq_candidateModulus_abs hn
          ⟨(Complex.arg_mem_Ioc z).1.le, (Complex.arg_mem_Ioc z).2⟩] at hw_mem
      linarith
  · intro hz
    rcases hz with rfl | hlt
    · exact h0_int
    · by_cases hz0 : z = 0
      · exact hz0 ▸ h0_int
      · let g : ℂ → ℝ := fun w ↦ candidateModulus n (Real.arccos (w.re / ‖w‖)) - ‖w‖
        have hφ_cont : ContinuousAt (fun w : ℂ ↦ Real.arccos (w.re / ‖w‖)) z :=
          Real.continuous_arccos.continuousAt.comp
            (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
              (norm_ne_zero_iff.mpr hz0))
        have hK_cont : ContinuousAt (fun w : ℂ ↦ candidateModulus n (Real.arccos (w.re / ‖w‖))) z :=
          (continuousWithinAt_univ
            (fun w : ℂ ↦ candidateModulus n (Real.arccos (w.re / ‖w‖))) z).mp
            (((continuousOn_candidateModulus hn) (Real.arccos (z.re / ‖z‖))
              ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩).comp
              (f := fun w : ℂ ↦ Real.arccos (w.re / ‖w‖))
              hφ_cont.continuousWithinAt
              fun w _ ↦ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
        have hg_cont : ContinuousAt g z := hK_cont.sub continuous_norm.continuousAt
        have hgz_pos : 0 < g z := by
          dsimp only [g]
          rw [← abs_arg_eq_arccos_re_div_norm hz0]
          linarith
        have hev : ∀ᶠ w in 𝓝 z, w ∈ karpelevicSet n := by
          filter_upwards
            [hg_cont.eventually (lt_mem_nhds hgz_pos), isOpen_compl_singleton.mem_nhds hz0]
            with w hw_pos hw0
          have harg := Complex.arg_mem_Ioc w
          rw [mem_karpelevicSet_iff_norm_le_radialMax (by omega) w,
            radialMax_eq_candidateModulus_abs hn ⟨harg.1.le, harg.2⟩,
            abs_arg_eq_arccos_re_div_norm hw0]
          dsimp only [g] at hw_pos
          linarith
        exact mem_interior_iff_mem_nhds.mpr hev

/-- Boundary characterization of $\Theta_n$ for $n \ge 4$:
$\partial \Theta_n = \{K_n(|\theta|) e^{i\theta} : -\pi \le \theta \le \pi\}$. -/
theorem frontier_karpelevicSet_eq_boundary_curve {n : ℕ} (hn : 4 ≤ n) :
    frontier (karpelevicSet n) =
      {z : ℂ | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi,
        z = (candidateModulus n |θ| : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} := by
  have hcl : IsClosed (karpelevicSet n) := (isCompact_karpelevicSet n).isClosed
  rw [hcl.frontier_eq]
  ext z
  simp only [Set.mem_sdiff, interior_karpelevicSet_eq hn, Set.mem_ofPred_eq, not_or, not_lt]
  constructor
  · rintro ⟨hz_mem, hz0, hz_ge⟩
    have harg := Complex.arg_mem_Ioc z
    have hz_le := (mem_karpelevicSet_iff_norm_le_radialMax (by omega) z).mp hz_mem
    rw [radialMax_eq_candidateModulus_abs hn ⟨harg.1.le, harg.2⟩] at hz_le
    refine ⟨z.arg, ⟨harg.1.le, harg.2⟩, ?_⟩
    rw [← le_antisymm hz_le hz_ge, Complex.norm_mul_exp_arg_mul_I]
  · rintro ⟨θ, hθ, rfl⟩
    have hK_pos : 0 < candidateModulus n |θ| := candidateModulus_abs_pos (by omega) hθ
    have hz_ne : (candidateModulus n |θ| : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hK_pos.ne') (Complex.exp_ne_zero _)
    have hz_norm : ‖(candidateModulus n |θ| : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ =
        candidateModulus n |θ| := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hK_pos.le]
    have habs_arg :
        |((candidateModulus n |θ| : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).arg| = |θ| := by
      rcases eq_or_lt_of_le hθ.1 with rfl | hgt
      · have hexp : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
          rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg_pi_mul_I]
        rw [hexp, mul_neg_one, ← Complex.ofReal_neg,
          Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hK_pos),
          abs_of_pos Real.pi_pos, abs_neg, abs_of_pos Real.pi_pos]
      · have harg_eq :
            ((candidateModulus n |θ| : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
          rw [Complex.exp_mul_I]
          exact Complex.arg_mul_cos_add_sin_mul_I hK_pos ⟨hgt, hθ.2⟩
        rw [harg_eq]
    have hz_mem : (candidateModulus n |θ| : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
        karpelevicSet n := by
      rw [mem_karpelevicSet_iff_le_radialMax (by omega) hK_pos.le θ,
        radialMax_eq_candidateModulus_abs hn hθ]
    refine ⟨hz_mem, hz_ne, ?_⟩
    rw [hz_norm, habs_arg]

/-- Star-convexity about `0` in terms of the boundary: for `n ≥ 4`, `karpelevicSet n` is the
union of all line segments joining `0` to points on `frontier (karpelevicSet n)`. -/
theorem karpelevicSet_star_convex_frontier {n : ℕ} (hn : 4 ≤ n) :
    karpelevicSet n = ⋃ w ∈ frontier (karpelevicSet n), segment ℝ (0 : ℂ) w := by
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hz
    rw [karpelevicSet_eq_polar hn] at hz
    rcases hz with ⟨θ, hθ, r, hr, rfl⟩
    have hK_pos : 0 < candidateModulus n |θ| := candidateModulus_abs_pos (by omega) hθ
    let w : ℂ := (candidateModulus n |θ| : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hw_front : w ∈ frontier (karpelevicSet n) := by
      rw [frontier_karpelevicSet_eq_boundary_curve hn]
      exact ⟨θ, hθ, rfl⟩
    refine ⟨w, hw_front, 1 - r / candidateModulus n |θ|, r / candidateModulus n |θ|,
      sub_nonneg.mpr ((div_le_one hK_pos).mpr hr.2), div_nonneg hr.1 hK_pos.le,
      by ring, ?_⟩
    rw [smul_zero, zero_add, Complex.real_smul, ← mul_assoc]
    congr 1
    exact_mod_cast div_mul_cancel₀ r hK_pos.ne'
  · rintro ⟨w, hw, a, b, ha, hb, hab, rfl⟩
    have hw_mem : w ∈ karpelevicSet n :=
      ((isCompact_karpelevicSet n).isClosed.closure_eq) ▸ frontier_subset_closure hw
    rw [smul_zero, zero_add, Complex.real_smul]
    exact smul_mem_karpelevicSet (by omega) hw_mem ⟨hb, by linarith⟩

/-! ### Full Karpelevič Theorem (`thm:karpelevic`, `eq:main-ito`) -/

private lemma karpelevicSet_three_segments :
    segment ℝ (Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)) (-1 / 2 : ℂ) ⊆
      frontier (karpelevicSet 3) ∧
    segment ℝ (-1 : ℂ) (-1 / 2 : ℂ) ⊆ frontier (karpelevicSet 3) ∧
    ∀ θ ∈ Set.Ico (2 * Real.pi / 3) Real.pi,
      (radialMax 3 θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
        segment ℝ (Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)) (-1 / 2 : ℂ) := by
  let ξ : ℂ := Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)
  have hcast : ((2 * Real.pi / 3 : ℝ) : ℂ) = (2 * Real.pi / 3 : ℂ) := by push_cast; rfl
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
  have hξ_re : ξ.re = -1 / 2 := by
    dsimp only [ξ]; rw [← hcast, Complex.exp_ofReal_mul_I_re, hcos]
  have hξ_im : ξ.im = Real.sin (2 * Real.pi / 3) := by
    dsimp only [ξ]; rw [← hcast, Complex.exp_ofReal_mul_I_im]
  have hξ_im_pos : 0 < ξ.im := by
    rw [hξ_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have htri_re : ∀ u ∈ convexHull ℝ ({(1 : ℂ), ξ, conj ξ} : Set ℂ), (-1 / 2 : ℝ) ≤ u.re := by
    intro u hu
    let H : Set ℂ := {v : ℂ | (-1 / 2 : ℝ) ≤ v.re}
    have hH_conv : Convex ℝ H := fun x hx y hy a b ha hb _ ↦ by
      simp only [H, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
      nlinarith
    have hsub : ({(1 : ℂ), ξ, conj ξ} : Set ℂ) ⊆ H := by
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;> simp [H, hξ_re]; norm_num
    exact convexHull_min hsub hH_conv hu
  have hhalf_tri : (-1 / 2 : ℂ) ∈ convexHull ℝ ({(1 : ℂ), ξ, conj ξ} : Set ℂ) := by
    have hξ_eq : (1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • conj ξ = (-1 / 2 : ℂ) := by
      apply Complex.ext
      · simp [Complex.real_smul, hξ_re]; ring
      · simp [Complex.real_smul, hξ_im]
    rw [← hξ_eq]
    exact (convex_convexHull ℝ _) (subset_convexHull _ _ (by simp))
      (subset_convexHull _ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
  have hseg_tri : segment ℝ ξ (-1 / 2 : ℂ) ⊆ convexHull ℝ ({(1 : ℂ), ξ, conj ξ} : Set ℂ) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull _ _ (by simp)) hhalf_tri
  have hfront_wit : ∀ w : ℂ, w ∈ karpelevicSet 3 →
      (∀ r > 0, ∃ w' ∈ Metric.ball w r, w'.re < -1 / 2 ∧ w'.im ≠ 0) →
      w ∈ frontier (karpelevicSet 3) := by
    intro w hw hwit
    rw [(isCompact_karpelevicSet 3).isClosed.frontier_eq]
    refine ⟨hw, fun hw_int ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hw_int)
    obtain ⟨w', hw'_ball, hw'_re, hw'_im⟩ := hwit r hr
    have hw'_mem : w' ∈ karpelevicSet 3 := interior_subset (hball hw'_ball)
    rw [karpelevicSet_three] at hw'_mem
    rcases hw'_mem with htri | hreal
    · linarith [htri_re w' htri]
    · exact hw'_im hreal.1
  have hball_pert : ∀ (w : ℂ) {r : ℝ}, 0 < r →
      (w - ((r / 4 : ℝ) : ℂ) + ((r / 4 : ℝ) : ℂ) * Complex.I) ∈ Metric.ball w r := by
    intro w r hr
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : (w - ((r / 4 : ℝ) : ℂ) + ((r / 4 : ℝ) : ℂ) * Complex.I) - w =
        -((r / 4 : ℝ) : ℂ) + ((r / 4 : ℝ) : ℂ) * Complex.I := by ring
    rw [hdiff]
    have hnorm : ‖-((r / 4 : ℝ) : ℂ) + ((r / 4 : ℝ) : ℂ) * Complex.I‖ ≤ r / 4 + r / 4 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    linarith
  refine ⟨fun w hw ↦ hfront_wit w (karpelevicSet_three ▸ Or.inl (hseg_tri hw)) ?_,
      fun w hw ↦ ?_, fun θ hθ ↦ ?_⟩
  · intro r hr
    rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
    let w : ℂ := a • ξ + b • (-1 / 2 : ℂ)
    refine ⟨w - ((r / 4 : ℝ) : ℂ) + ((r / 4 : ℝ) : ℂ) * Complex.I, hball_pert w hr, ?_, ?_⟩
    · have hw_re : w.re = -1 / 2 := by
        simp only [w, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hξ_re, Complex.neg_re, Complex.div_ofNat_re,
          Complex.one_re]
        linarith
      simp [hw_re]; linarith
    · have hw_im : 0 ≤ w.im := by
        have him : w.im = a * ξ.im := by simp [w, Complex.real_smul]
        rw [him]
        exact mul_nonneg ha hξ_im_pos.le
      simp; linarith
  · rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
    let w : ℂ := a • (-1 : ℂ) + b • (-1 / 2 : ℂ)
    have hw_im : w.im = 0 := by simp [w, Complex.real_smul]
    have hw_re : w.re ∈ Set.Icc (-1 : ℝ) (-1 / 2) := by
      have hrew : w.re = a * (-1) + b * (-1 / 2) := by simp [w, Complex.real_smul]
      rw [hrew]; constructor <;> nlinarith
    refine hfront_wit w (karpelevicSet_three ▸ Or.inr ⟨hw_im, hw_re⟩) fun r hr ↦ ?_
    refine ⟨w - ((r / 4 : ℝ) : ℂ) + ((r / 4 : ℝ) : ℂ) * Complex.I, hball_pert w hr, ?_, ?_⟩
    · simp; linarith [hw_re.2]
    · simp [hw_im]; linarith
  · rcases eq_or_lt_of_le hθ.1 with rfl | hθ_gt
    · have hξ_mem : ξ ∈ karpelevicSet 3 :=
        karpelevicSet_three ▸ Or.inl (subset_convexHull _ _ (by right; left; rfl))
      have hξ_mem' :
          (1 : ℂ) * Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) ∈ karpelevicSet 3 := by
        rw [one_mul, hcast]; exact hξ_mem
      have hR1 : radialMax 3 (2 * Real.pi / 3) = 1 :=
        le_antisymm (radialMax_le_one 3 _)
          ((mem_karpelevicSet_iff_le_radialMax (by omega) zero_le_one _).mp (by
            simpa using hξ_mem'))
      have hgoal : (radialMax 3 (2 * Real.pi / 3) : ℂ) *
          Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = ξ := by
        rw [hR1, Complex.ofReal_one, one_mul]; dsimp only [ξ]; rw [hcast]
      exact hgoal ▸ left_mem_segment ℝ ξ (-1 / 2 : ℂ)
    · have hpi := Real.pi_pos
      have hcos_neg : Real.cos θ < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [hθ.2, hpi])
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hθ.2
      let ρ₀ : ℝ := -1 / (2 * Real.cos θ)
      have hρ₀_pos : 0 < ρ₀ := div_pos_of_neg_of_neg (by norm_num) (by linarith)
      have hsin_add_neg : Real.sin (θ + Real.pi / 3) < 0 := by
        rw [show θ + Real.pi / 3 = (θ - 2 * Real.pi / 3) + Real.pi by ring, Real.sin_add_pi,
          neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2, hpi])
      have hsin_lt : Real.sin θ * (1 / 2) + Real.cos θ * ξ.im < 0 := by
        rwa [hξ_im, hsin, ← Real.cos_pi_div_three, ← Real.sin_add]
      have him_lt : ρ₀ * Real.sin θ < ξ.im := by
        have hmul : 2 * (-Real.cos θ) * (ρ₀ * Real.sin θ) = Real.sin θ := by
          dsimp [ρ₀]; field_simp [hcos_neg.ne]
        have hlt2 : Real.sin θ < 2 * (-Real.cos θ) * ξ.im := by linarith
        nlinarith [show 0 < 2 * (-Real.cos θ) by linarith]
      let t : ℝ := ρ₀ * Real.sin θ / ξ.im
      have ht0 : 0 < t := div_pos (mul_pos hρ₀_pos hsin_pos) hξ_im_pos
      have ht1 : t < 1 := (div_lt_one hξ_im_pos).mpr him_lt
      let w : ℂ := (ρ₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hw_seg : w ∈ segment ℝ ξ (-1 / 2 : ℂ) := by
        rw [segment_symm]
        refine ⟨1 - t, t, sub_nonneg.mpr ht1.le, ht0.le, by ring, Complex.ext ?_ ?_⟩
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re, Complex.div_ofNat_re,
            Complex.one_re, hξ_re, w, Complex.exp_ofReal_mul_I_re]
          dsimp only [ρ₀]; field_simp [hcos_neg.ne]; ring
        · simp only [Complex.real_smul, w, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, Complex.neg_im, Complex.div_ofNat_im,
            Complex.one_im, neg_zero, zero_div, Complex.exp_ofReal_mul_I_im]
          dsimp only [t]; field_simp [hξ_im_pos.ne']
          ring
      have hw_mem : w ∈ karpelevicSet 3 := karpelevicSet_three ▸ Or.inl (hseg_tri hw_seg)
      have hρ₀_le : ρ₀ ≤ radialMax 3 θ :=
        (mem_karpelevicSet_iff_le_radialMax (by omega) hρ₀_pos.le θ).mp hw_mem
      have hz_mem : (radialMax 3 θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
          karpelevicSet 3 := radialMax_mul_exp_mem_karpelevicSet (by omega) θ
      have hz_im : 0 < ((radialMax 3 θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
        exact mul_pos (lt_of_lt_of_le hρ₀_pos hρ₀_le) hsin_pos
      have hz_tri : (radialMax 3 θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
          convexHull ℝ ({(1 : ℂ), ξ, conj ξ} : Set ℂ) := by
        rw [karpelevicSet_three] at hz_mem
        rcases hz_mem with htri | hreal
        · exact htri
        · linarith [hreal.1]
      have hz_re := htri_re _ hz_tri
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re] at hz_re
      have hle_ρ₀ : radialMax 3 θ ≤ ρ₀ := by
        dsimp only [ρ₀]; rw [le_div_iff_of_neg (by linarith)]; linarith
      rwa [le_antisymm hle_ρ₀ hρ₀_le]

/-- **Karpelevič theorem, in Ito form (`thm:karpelevic`, `eq:main-ito`, `prop:low-orders`)**:
1. For `n ≥ 4`, each consecutive pair `f < g` in `F_n^+` determines an upper boundary arc on
   `[2π f, 2π g]` of `Θ_n` joining `exp (2π i f)` to `exp (2π i g)` (continuous and positive,
   strictly decreasing/increasing along the Ito polynomial branch
   `z^s (z^q - β)^m = (1 - β)^m z^{mq}` as `β` varies bijectively over `(0, 1)`, reflected by
   conjugation when `g.den < f.den`), and matching the unique trigonometric solution `ρ ∈ (0, 1)`
   of `ρ^{s/m} sin A + ρ^q sin B = sin (A + B)`.
2. Polar star-convex description `karpelevicSet n` and boundary `frontier (karpelevicSet n)` on
   `[-π, π]` via conjugation symmetry.
3. Unit-circle points are exactly the roots of unity of orders `1 ≤ l ≤ n`.
4. Low-order regions `karpelevicSet 1`, `karpelevicSet 2`, `karpelevicSet 3` with
   `radialMax 3 θ = candidateModulus 3 θ`, `lim_{θ ↑ π} R_3(θ) = 1 / 2`,
   the vertical boundary segment from `exp(2π i/3)` to `-1/2` followed by `[-1, -1/2]`, and
   `R_3(θ) ≤ K_4(θ)`.
-/
theorem karpelevic_boundary_theorem :
    (∀ n : ℕ, 4 ≤ n →
      (∀ θ ∈ Set.Icc (-Real.pi) Real.pi, radialMax n θ = candidateModulus n |θ|) ∧
      karpelevicSet n = ⋃ w ∈ frontier (karpelevicSet n), segment ℝ (0 : ℂ) w ∧
      frontier (karpelevicSet n) =
        {z : ℂ | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi,
          z = (candidateModulus n |θ| : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} ∧
      ContinuousOn (fun θ : ℝ ↦ (radialMax n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Set.Icc (-Real.pi) Real.pi) ∧
      (∀ f g : ℚ, IsConsecutiveFareyPos n f g →
        ((f.den < g.den →
          let p := f.num; let q := f.den; let r := g.num; let s := g.den; let m := arcM n q
          let βfun := fun θ : ℝ ↦ branchBeta q (arcA q p θ) (arcB m s r θ)
            (candidateRoot q s m (arcA q p θ) (arcB m s r θ))
          q < s ∧ r * (q : ℤ) - p * (s : ℤ) = 1 ∧
          StrictAntiOn βfun (Set.Ioo (2 * Real.pi * (f : ℝ)) (2 * Real.pi * (g : ℝ))) ∧
          Set.BijOn βfun (Set.Ioo (2 * Real.pi * (f : ℝ)) (2 * Real.pi * (g : ℝ)))
            (Set.Ioo 0 1) ∧
          Filter.Tendsto βfun (𝓝[>] (2 * Real.pi * (f : ℝ))) (𝓝 1) ∧
          Filter.Tendsto βfun (𝓝[<] (2 * Real.pi * (g : ℝ))) (𝓝 0) ∧
          Filter.Tendsto
            (fun θ : ℝ ↦ (radialMax n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (𝓝[>] (2 * Real.pi * (f : ℝ)))
            (𝓝 (Complex.exp ((2 * Real.pi * (f : ℝ) : ℂ) * Complex.I))) ∧
          Filter.Tendsto
            (fun θ : ℝ ↦ (radialMax n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (𝓝[<] (2 * Real.pi * (g : ℝ)))
            (𝓝 (Complex.exp ((2 * Real.pi * (g : ℝ) : ℂ) * Complex.I))) ∧
          ∀ θ ∈ Set.Ioo (2 * Real.pi * (f : ℝ)) (2 * Real.pi * (g : ℝ)),
            let z := (radialMax n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
            let ρ := radialMax n θ; let β := βfun θ
            z ∈ frontier (karpelevicSet n) ∧ ρ ∈ Set.Ioo 0 1 ∧
            radialEqLHS q s m (arcA q p θ) (arcB m s r θ) ρ =
              Real.sin (arcA q p θ + arcB m s r θ) ∧
            (∀ ρ' ∈ Set.Ioo 0 1,
              radialEqLHS q s m (arcA q p θ) (arcB m s r θ) ρ' =
                Real.sin (arcA q p θ + arcB m s r θ) → ρ' = ρ) ∧
            z ^ s * (z ^ q - (β : ℂ)) ^ m = ((1 - β : ℝ) : ℂ) ^ m * z ^ (m * q)) ∧
        (g.den < f.den →
          let p := (1 - g).num; let q := (1 - g).den
          let r := (1 - f).num; let s := (1 - f).den; let m := arcM n q
          let βfun := fun θ : ℝ ↦ branchBeta q (arcA q p (2 * Real.pi - θ))
            (arcB m s r (2 * Real.pi - θ))
            (candidateRoot q s m (arcA q p (2 * Real.pi - θ)) (arcB m s r (2 * Real.pi - θ)))
          q < s ∧ r * (q : ℤ) - p * (s : ℤ) = 1 ∧
          StrictMonoOn βfun (Set.Ioo (2 * Real.pi * (f : ℝ)) (2 * Real.pi * (g : ℝ))) ∧
          Set.BijOn βfun (Set.Ioo (2 * Real.pi * (f : ℝ)) (2 * Real.pi * (g : ℝ)))
            (Set.Ioo 0 1) ∧
          Filter.Tendsto βfun (𝓝[>] (2 * Real.pi * (f : ℝ))) (𝓝 0) ∧
          Filter.Tendsto βfun (𝓝[<] (2 * Real.pi * (g : ℝ))) (𝓝 1) ∧
          Filter.Tendsto
            (fun θ : ℝ ↦ (radialMax n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (𝓝[>] (2 * Real.pi * (f : ℝ)))
            (𝓝 (Complex.exp ((2 * Real.pi * (f : ℝ) : ℂ) * Complex.I))) ∧
          Filter.Tendsto
            (fun θ : ℝ ↦ (radialMax n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (𝓝[<] (2 * Real.pi * (g : ℝ)))
            (𝓝 (Complex.exp ((2 * Real.pi * (g : ℝ) : ℂ) * Complex.I))) ∧
          ∀ θ ∈ Set.Ioo (2 * Real.pi * (f : ℝ)) (2 * Real.pi * (g : ℝ)),
            let z := (radialMax n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
            let w := conj z; let ϑ := 2 * Real.pi - θ
            let ρ := radialMax n θ; let β := βfun θ
            z ∈ frontier (karpelevicSet n) ∧
            w = (ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I) ∧
            ρ ∈ Set.Ioo 0 1 ∧
            radialEqLHS q s m (arcA q p ϑ) (arcB m s r ϑ) ρ =
              Real.sin (arcA q p ϑ + arcB m s r ϑ) ∧
            (∀ ρ' ∈ Set.Ioo 0 1,
              radialEqLHS q s m (arcA q p ϑ) (arcB m s r ϑ) ρ' =
                Real.sin (arcA q p ϑ + arcB m s r ϑ) → ρ' = ρ) ∧
            w ^ s * (w ^ q - (β : ℂ)) ^ m = ((1 - β : ℝ) : ℂ) ^ m * w ^ (m * q))))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ μ : ℂ, ‖μ‖ = 1 →
      (μ ∈ karpelevicSet n ↔ ∃ l : ℕ, 1 ≤ l ∧ l ≤ n ∧ μ ^ l = 1)) ∧
    karpelevicSet 1 = {1} ∧
    karpelevicSet 2 = {z : ℂ | z.im = 0 ∧ z.re ∈ Set.Icc (-1 : ℝ) 1} ∧
    karpelevicSet 3 =
      convexHull ℝ ({(1 : ℂ), Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I),
        conj (Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I))} : Set ℂ) ∪
      {z : ℂ | z.im = 0 ∧ z.re ∈ Set.Icc (-1 : ℝ) (-1 / 2)} ∧
    segment ℝ (Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)) (-1 / 2 : ℂ) ⊆
      frontier (karpelevicSet 3) ∧
    segment ℝ (-1 : ℂ) (-1 / 2 : ℂ) ⊆ frontier (karpelevicSet 3) ∧
    (∀ θ ∈ Set.Ico (2 * Real.pi / 3) Real.pi,
      (radialMax 3 θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
        segment ℝ (Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I)) (-1 / 2 : ℂ)) ∧
    (∀ θ ∈ Set.Icc 0 Real.pi, radialMax 3 θ = candidateModulus 3 θ) ∧
    Filter.Tendsto (radialMax 3) (𝓝[<] Real.pi) (𝓝 (1 / 2)) ∧
    (∀ θ ∈ Set.Icc 0 Real.pi, radialMax 3 θ ≤ candidateModulus 4 θ) := by
  refine ⟨fun n hn ↦ ⟨fun θ hθ ↦ radialMax_eq_candidateModulus_abs hn hθ,
      karpelevicSet_star_convex_frontier hn,
      frontier_karpelevicSet_eq_boundary_curve hn,
      ?_, fun f g hcons ↦ ?_⟩,
    fun n hn μ hnorm ↦ mem_karpelevicSet_of_norm_eq_one_iff hn hnorm,
    karpelevicSet_one, karpelevicSet_two, karpelevicSet_three,
    karpelevicSet_three_segments.1, karpelevicSet_three_segments.2.1,
    karpelevicSet_three_segments.2.2,
    fun _ hθ ↦ radialMax_three_eq hθ, tendsto_radialMax_three_pi,
    fun _ hθ ↦ radialMax_three_le_candidateModulus_four hθ⟩
  · have hcont_K : ContinuousOn (fun θ : ℝ ↦ candidateModulus n |θ|)
        (Set.Icc (-Real.pi) Real.pi) :=
      (continuousOn_candidateModulus hn).comp continuous_abs.continuousOn
        fun θ hθ ↦ ⟨abs_nonneg θ, abs_le.mpr hθ⟩
    have hcont_cur : ContinuousOn
        (fun θ : ℝ ↦ (candidateModulus n |θ| : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Set.Icc (-Real.pi) Real.pi) :=
      (Complex.continuous_ofReal.comp_continuousOn hcont_K).mul
        (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    exact hcont_cur.congr fun θ hθ ↦ by rw [radialMax_eq_candidateModulus_abs hn hθ]
  · have hpi := Real.pi_pos
    have h2pi := Real.two_pi_pos
    have hfg_lt : 2 * Real.pi * (f : ℝ) < 2 * Real.pi * (g : ℝ) :=
      mul_lt_mul_of_pos_left ((Rat.cast_lt (K := ℝ)).mpr hcons.1.lt) h2pi
    have hf0 : 0 ≤ (f : ℝ) := by
      exact_mod_cast (Rat.mem_fareyFinset.mp hcons.1.left_mem).1.1
    have hg_half : (g : ℝ) ≤ 1 / 2 := by
      simpa [Rat.cast_div] using
        (show (g : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) from by exact_mod_cast hcons.2.2)
    have hf_theta : 2 * Real.pi * (f : ℝ) ∈ Set.Icc 0 Real.pi :=
      ⟨mul_nonneg h2pi.le hf0,
        by nlinarith [(Rat.cast_lt (K := ℝ)).mpr hcons.1.lt, hpi, hg_half]⟩
    have hg_theta : 2 * Real.pi * (g : ℝ) ∈ Set.Icc 0 Real.pi :=
      ⟨mul_nonneg h2pi.le (hf0.trans ((Rat.cast_lt (K := ℝ)).mpr hcons.1.lt).le),
        by nlinarith [hpi, hg_half]⟩
    have hcont_arc : ContinuousOn
        (fun θ : ℝ ↦ (radialMax n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Set.Icc 0 Real.pi) := by
      have hcont_cur : ContinuousOn
          (fun θ : ℝ ↦ (candidateModulus n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Set.Icc 0 Real.pi) :=
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_candidateModulus hn)).mul
          (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      exact hcont_cur.congr fun θ hθ ↦ by rw [radialMax_eq_candidateModulus hn hθ]
    have htend_f : Filter.Tendsto
        (fun θ : ℝ ↦ (radialMax n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (𝓝[>] (2 * Real.pi * (f : ℝ)))
        (𝓝 (Complex.exp ((2 * Real.pi * (f : ℝ) : ℂ) * Complex.I))) := by
      have hc := (hcont_arc (2 * Real.pi * (f : ℝ)) hf_theta).tendsto
      have hf_mem := mem_fareyPos_iff.mpr ⟨hcons.1.left_mem, hcons.2.1⟩
      have hRf : radialMax n (2 * Real.pi * (f : ℝ)) = 1 := by
        rw [radialMax_eq_candidateModulus hn hf_theta]
        exact candidateModulus_eq_one_of_mem hf_theta.1 hf_theta.2 hf_mem
          (by field_simp [h2pi.ne'])
      rw [hRf, Complex.ofReal_one, one_mul, show ((2 * Real.pi * (f : ℝ) : ℝ) : ℂ) =
        (2 * Real.pi * (f : ℝ) : ℂ) by push_cast; rfl] at hc
      exact hc.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hfg_lt) fun _ h ↦
          ⟨by linarith [h.1, hf_theta.1], by linarith [h.2, hg_theta.2]⟩)))
    have htend_g : Filter.Tendsto
        (fun θ : ℝ ↦ (radialMax n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (𝓝[<] (2 * Real.pi * (g : ℝ)))
        (𝓝 (Complex.exp ((2 * Real.pi * (g : ℝ) : ℂ) * Complex.I))) := by
      have hc := (hcont_arc (2 * Real.pi * (g : ℝ)) hg_theta).tendsto
      have hg_mem := mem_fareyPos_iff.mpr ⟨hcons.1.right_mem, hcons.2.2⟩
      have hRg : radialMax n (2 * Real.pi * (g : ℝ)) = 1 := by
        rw [radialMax_eq_candidateModulus hn hg_theta]
        exact candidateModulus_eq_one_of_mem hg_theta.1 hg_theta.2 hg_mem
          (by field_simp [h2pi.ne'])
      rw [hRg, Complex.ofReal_one, one_mul, show ((2 * Real.pi * (g : ℝ) : ℝ) : ℂ) =
        (2 * Real.pi * (g : ℝ) : ℂ) by push_cast; rfl] at hc
      exact hc.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT hfg_lt) fun _ h ↦
          ⟨by linarith [h.1, hf_theta.1], by linarith [h.2, hg_theta.2]⟩)))
    let xmid : ℝ := ((f : ℝ) + (g : ℝ)) / 2
    have hxmid_lo : (f : ℝ) < xmid := by
      dsimp [xmid]; linarith [(Rat.cast_lt (K := ℝ)).mpr hcons.1.lt]
    have hxmid_hi : xmid < (g : ℝ) := by
      dsimp [xmid]; linarith [(Rat.cast_lt (K := ℝ)).mpr hcons.1.lt]
    have hspec0 := orientFareyPair_spec (by omega) hcons hxmid_lo hxmid_hi
    have hbud4_0 := angle_budget_four_le hn hcons hxmid_lo hxmid_hi
    have hbij0 := bijOn_beta_branch hn hcons
    constructor
    · intro hden_lt
      have hor0 : orientFareyPair f g xmid = (f.num, f.den, g.num, g.den, xmid) :=
        orientFareyPair_of_le hden_lt.le xmid
      dsimp only at hspec0 hbud4_0 hbij0
      rw [hor0] at hspec0 hbud4_0 hbij0
      dsimp only at hspec0 hbud4_0 hbij0
      have hf_eq : (f : ℝ) = (f.num : ℝ) / f.den := by
        simpa [Rat.cast_div] using congrArg (Rat.cast (K := ℝ)) f.num_div_den.symm
      have hg_eq : (g : ℝ) = (g.num : ℝ) / g.den := by
        simpa [Rat.cast_div] using congrArg (Rat.cast (K := ℝ)) g.num_div_den.symm
      have hpf_eq : 2 * Real.pi * (f : ℝ) = 2 * Real.pi * (f.num : ℝ) / f.den := by
        rw [hf_eq]; ring
      have hpg_eq : 2 * Real.pi * (g : ℝ) = 2 * Real.pi * (g.num : ℝ) / g.den := by
        rw [hg_eq]; ring
      have htend_b := tendsto_beta_branch_endpoints hspec0.1 hden_lt
        hspec0.2.2.2.2.2.2.2.2.2.2.2.2.1 hspec0.2.2.2.2.2.1 hbud4_0.1 hbud4_0.2.1
      dsimp only at htend_b
      rw [← hpf_eq, ← hpg_eq] at hbij0 htend_b
      refine ⟨hden_lt, hspec0.2.2.2.2.2.1, hbij0.1, hbij0.2, htend_b.1, htend_b.2,
        htend_f, htend_g, fun θ hθ ↦ ?_⟩
      let x : ℝ := θ / (2 * Real.pi)
      have hfx : (f : ℝ) < x := (lt_div_iff₀ h2pi).mpr (by linarith [hθ.1])
      have hxg : x < (g : ℝ) := (div_lt_iff₀ h2pi).mpr (by linarith [hθ.2])
      have hθ_Icc : θ ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith [hf_theta.1, hθ.1], by linarith [hg_theta.2, hθ.2]⟩
      have hθ_abs : |θ| = θ := abs_of_nonneg hθ_Icc.1
      have hR_eq_K : radialMax n θ = candidateModulus n θ :=
        radialMax_eq_candidateModulus hn hθ_Icc
      have horx : orientFareyPair f g x = (f.num, f.den, g.num, g.den, x) :=
        orientFareyPair_of_le hden_lt.le x
      have hmod := candidateModulus_eq_of_between (by omega) hcons hfx hxg
      have hbud := angle_budget (by omega) hcons hfx hxg
      have heqpar := equal_parameters_of_farey_arc (by omega) hcons hfx hxg
      dsimp only at hmod hbud heqpar
      rw [horx] at hmod hbud heqpar
      dsimp only at hmod hbud heqpar
      have h2pix : 2 * Real.pi * x = θ := by dsimp only [x]; field_simp [h2pi.ne']
      rw [h2pix] at hmod hbud heqpar
      have hρ_eq : radialMax n θ =
          candidateRoot f.den g.den (arcM n f.den) (arcA f.den f.num θ)
            (arcB (arcM n f.den) g.den g.num θ) := hR_eq_K.trans hmod
      have hroot_mem := candidateRoot_mem_Ioo hspec0.1 (lt_trans hspec0.1 hden_lt)
        hspec0.2.2.2.2.2.2.2.2.2.2.2.2.1 hbud.2.2.2.1 hbud.2.2.2.2.1 hbud.2.2.2.2.2.1
      have hroot_eq := radialEqLHS_candidateRoot hspec0.1 (lt_trans hspec0.1 hden_lt)
        hspec0.2.2.2.2.2.2.2.2.2.2.2.2.1 hbud.2.2.2.1 hbud.2.2.2.2.1 hbud.2.2.2.2.2.1
      refine ⟨?_, by rwa [hρ_eq], by rwa [hρ_eq], fun ρ' hρ' heq' ↦ ?_, ?_⟩
      · rw [frontier_karpelevicSet_eq_boundary_curve hn]
        exact ⟨θ, ⟨by linarith [hθ_Icc.1], hθ_Icc.2⟩, by rw [hθ_abs, hR_eq_K]⟩
      · exact ((candidateRoot_eq_iff hspec0.1 (lt_trans hspec0.1 hden_lt)
          hspec0.2.2.2.2.2.2.2.2.2.2.2.2.1 hbud.2.2.2.1 hbud.2.2.2.2.1 hbud.2.2.2.2.2.1
          hρ'.1.le).mpr heq').symm.trans hρ_eq.symm
      · have hα_eq : branchAlpha g.den (arcM n f.den) (arcA f.den f.num θ)
            (arcB (arcM n f.den) g.den g.num θ) (candidateRoot f.den g.den (arcM n f.den)
              (arcA f.den f.num θ) (arcB (arcM n f.den) g.den g.num θ)) =
            1 - branchBeta f.den (arcA f.den f.num θ) (arcB (arcM n f.den) g.den g.num θ)
              (candidateRoot f.den g.den (arcM n f.den) (arcA f.den f.num θ)
                (arcB (arcM n f.den) g.den g.num θ)) := by linarith [heqpar.2.2.1]
        dsimp only
        rw [hρ_eq]
        have hito := heqpar.2.2.2.2.2.1
        rw [hα_eq] at hito
        simpa [Complex.ofReal_sub, Complex.ofReal_one] using hito
    · intro hden_gt
      have hor0 : orientFareyPair f g xmid =
          ((1 - g).num, (1 - g).den, (1 - f).num, (1 - f).den, 1 - xmid) :=
        orientFareyPair_of_lt hden_gt xmid
      dsimp only at hspec0 hbud4_0 hbij0
      rw [hor0] at hspec0 hbud4_0 hbij0
      dsimp only at hspec0 hbud4_0 hbij0
      let p := (1 - g).num; let q := (1 - g).den
      let r := (1 - f).num; let s := (1 - f).den; let m := arcM n q
      have hqs : q < s := by
        dsimp [q, s]; rw [one_sub_den_eq_self', one_sub_den_eq_self']; exact hden_gt
      have hp_eq : 2 * Real.pi * (p : ℝ) / q = 2 * Real.pi - 2 * Real.pi * (g : ℝ) := by
        have hg1 : ((1 - g : ℚ) : ℝ) = (p : ℝ) / q := by
          dsimp only [p, q]
          simpa [Rat.cast_div] using congrArg (Rat.cast (K := ℝ)) (1 - g).num_div_den.symm
        calc 2 * Real.pi * (p : ℝ) / q = 2 * Real.pi * ((p : ℝ) / q) := by ring
          _ = 2 * Real.pi * ((1 - g : ℚ) : ℝ) := by rw [hg1]
          _ = 2 * Real.pi - 2 * Real.pi * (g : ℝ) := by push_cast; ring
      have hr_eq : 2 * Real.pi * (r : ℝ) / s = 2 * Real.pi - 2 * Real.pi * (f : ℝ) := by
        have hf1 : ((1 - f : ℚ) : ℝ) = (r : ℝ) / s := by
          dsimp only [r, s]
          simpa [Rat.cast_div] using congrArg (Rat.cast (K := ℝ)) (1 - f).num_div_den.symm
        calc 2 * Real.pi * (r : ℝ) / s = 2 * Real.pi * ((r : ℝ) / s) := by ring
          _ = 2 * Real.pi * ((1 - f : ℚ) : ℝ) := by rw [hf1]
          _ = 2 * Real.pi - 2 * Real.pi * (f : ℝ) := by push_cast; ring
      let β₀ : ℝ → ℝ := fun ϑ ↦ branchBeta q (arcA q p ϑ) (arcB m s r ϑ)
        (candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ))
      have htend_b := tendsto_beta_branch_endpoints hspec0.1 hqs
        hspec0.2.2.2.2.2.2.2.2.2.2.2.2.1 hspec0.2.2.2.2.2.1 hbud4_0.1 hbud4_0.2.1
      dsimp only at htend_b
      have hsub_gt : Filter.Tendsto (fun θ : ℝ ↦ 2 * Real.pi - θ)
          (𝓝[>] (2 * Real.pi * (f : ℝ))) (𝓝[<] (2 * Real.pi * (r : ℝ) / s)) := by
        rw [hr_eq, tendsto_nhdsWithin_iff]
        exact ⟨(continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ h ↦ sub_lt_sub_left h _⟩
      have hsub_lt : Filter.Tendsto (fun θ : ℝ ↦ 2 * Real.pi - θ)
          (𝓝[<] (2 * Real.pi * (g : ℝ))) (𝓝[>] (2 * Real.pi * (p : ℝ) / q)) := by
        rw [hp_eq, tendsto_nhdsWithin_iff]
        exact ⟨(continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ h ↦ sub_lt_sub_left h _⟩
      have hphi_bij : Set.BijOn (fun θ : ℝ ↦ 2 * Real.pi - θ)
          (Set.Ioo (2 * Real.pi * (f : ℝ)) (2 * Real.pi * (g : ℝ)))
          (Set.Ioo (2 * Real.pi * (p : ℝ) / q) (2 * Real.pi * (r : ℝ) / s)) := by
        refine ⟨fun θ hθ ↦ ?_, fun θ₁ _ θ₂ _ h ↦ by linarith, fun ϑ hϑ ↦ ?_⟩
        · rw [hp_eq, hr_eq]; exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
        · rw [hp_eq, hr_eq] at hϑ
          exact ⟨2 * Real.pi - ϑ, ⟨by linarith [hϑ.2], by linarith [hϑ.1]⟩, by ring⟩
      have hmono : StrictMonoOn (fun θ : ℝ ↦ β₀ (2 * Real.pi - θ))
          (Set.Ioo (2 * Real.pi * (f : ℝ)) (2 * Real.pi * (g : ℝ))) := fun θ₁ h1 θ₂ h2 hlt ↦
        hbij0.1 (hphi_bij.1 h2) (hphi_bij.1 h1) (by linarith)
      refine ⟨hqs, hspec0.2.2.2.2.2.1, hmono, hbij0.2.comp hphi_bij,
        htend_b.2.comp hsub_gt, htend_b.1.comp hsub_lt, htend_f, htend_g, fun θ hθ ↦ ?_⟩
      let x : ℝ := θ / (2 * Real.pi)
      have hfx : (f : ℝ) < x := (lt_div_iff₀ h2pi).mpr (by linarith [hθ.1])
      have hxg : x < (g : ℝ) := (div_lt_iff₀ h2pi).mpr (by linarith [hθ.2])
      have hθ_Icc : θ ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith [hf_theta.1, hθ.1], by linarith [hg_theta.2, hθ.2]⟩
      have hθ_abs : |θ| = θ := abs_of_nonneg hθ_Icc.1
      have hR_eq_K : radialMax n θ = candidateModulus n θ :=
        radialMax_eq_candidateModulus hn hθ_Icc
      have horx : orientFareyPair f g x = (p, q, r, s, 1 - x) :=
        orientFareyPair_of_lt hden_gt x
      have hmod := candidateModulus_eq_of_between (by omega) hcons hfx hxg
      have hbud := angle_budget (by omega) hcons hfx hxg
      have heqpar := equal_parameters_of_farey_arc (by omega) hcons hfx hxg
      dsimp only at hmod hbud heqpar
      rw [horx] at hmod hbud heqpar
      dsimp only at hmod hbud heqpar
      have h2pix : 2 * Real.pi * (1 - x) = 2 * Real.pi - θ := by
        dsimp only [x]; field_simp [h2pi.ne']
      rw [h2pix] at hmod hbud heqpar
      have hρ_eq : radialMax n θ =
          candidateRoot q s m (arcA q p (2 * Real.pi - θ)) (arcB m s r (2 * Real.pi - θ)) :=
        hR_eq_K.trans hmod
      have hs_pos : 0 < s := lt_trans hspec0.1 hqs
      have hroot_mem := candidateRoot_mem_Ioo hspec0.1 hs_pos
        hspec0.2.2.2.2.2.2.2.2.2.2.2.2.1 hbud.2.2.2.1 hbud.2.2.2.2.1 hbud.2.2.2.2.2.1
      have hconj_eq : conj ((radialMax n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          (radialMax n θ : ℂ) * Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) := by
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        have h1 : (θ : ℂ) * -Complex.I =
            ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I -
              ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [h1, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
      refine ⟨?_, hconj_eq, by rwa [hρ_eq], ?_, fun ρ' hρ' heq' ↦ ?_, ?_⟩
      · rw [frontier_karpelevicSet_eq_boundary_curve hn]
        exact ⟨θ, ⟨by linarith [hθ_Icc.1], hθ_Icc.2⟩, by rw [hθ_abs, hR_eq_K]⟩
      · rw [hρ_eq]
        exact radialEqLHS_candidateRoot hspec0.1 hs_pos hspec0.2.2.2.2.2.2.2.2.2.2.2.2.1
          hbud.2.2.2.1 hbud.2.2.2.2.1 hbud.2.2.2.2.2.1
      · exact ((candidateRoot_eq_iff hspec0.1 hs_pos hspec0.2.2.2.2.2.2.2.2.2.2.2.2.1
          hbud.2.2.2.1 hbud.2.2.2.2.1 hbud.2.2.2.2.2.1 hρ'.1.le).mpr heq').symm.trans hρ_eq.symm
      · have hα_eq : branchAlpha s m (arcA q p (2 * Real.pi - θ))
            (arcB m s r (2 * Real.pi - θ)) (candidateRoot q s m (arcA q p (2 * Real.pi - θ))
              (arcB m s r (2 * Real.pi - θ))) =
            1 - branchBeta q (arcA q p (2 * Real.pi - θ)) (arcB m s r (2 * Real.pi - θ))
              (candidateRoot q s m (arcA q p (2 * Real.pi - θ))
                (arcB m s r (2 * Real.pi - θ))) := by linarith [heqpar.2.2.1]
        dsimp only
        rw [hconj_eq, hρ_eq]
        have hito := heqpar.2.2.2.2.2.1
        rw [hα_eq] at hito
        exact hito

/-- Non-vacuity witness at order `8` via the worked `eight_state_example`: the hypotheses of
`karpelevic_boundary_theorem` are inhabited at `n = 8` with a genuine nonreal interior
eigenvalue `ζ ∈ karpelevicSet 8` (`0 < ‖ζ‖ < 1`, `ζ.im ≠ 0`) and consecutive `F_8^+` pairs
witnessing both Farey orientations (`(1/3, 3/8)` with `f.den < g.den` and `(2/7, 1/3)` with
`g.den < f.den`). -/
theorem karpelevic_nonvacuity_witness :
    ∃ (ρ : ℝ) (ζ : ℂ), 4 ≤ (8 : ℕ) ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ζ = (ρ : ℂ) * Complex.exp (((5 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) ∧
      ζ ∈ karpelevicSet 8 ∧ ζ.im ≠ 0 ∧ 0 < ‖ζ‖ ∧ ‖ζ‖ < 1 ∧
      IsConsecutiveFareyPos 8 (1 / 3) (3 / 8) ∧ (1 / 3 : ℚ).den < (3 / 8 : ℚ).den ∧
      IsConsecutiveFareyPos 8 (2 / 7) (1 / 3) ∧ (1 / 3 : ℚ).den < (2 / 7 : ℚ).den := by
  obtain ⟨⟨ρ, hρ, _⟩, hall⟩ := eight_state_example
  have hmem := (hall ρ hρ.1 hρ.2).2.2.2.2.2.2
  let ζ : ℂ := (ρ : ℂ) * Complex.exp (((5 * Real.pi / 7 : ℝ) : ℂ) * Complex.I)
  have hnorm : ‖ζ‖ = ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ.1.1.le]
  have him : ζ.im ≠ 0 := by
    have him_eq : ζ.im = ρ * Real.sin (5 * Real.pi / 7) := by
      dsimp only [ζ]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    rw [him_eq]
    exact (mul_pos hρ.1.1 (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [Real.pi_pos]))).ne'
  have hf13 : (1 / 3 : ℚ) ∈ fareyPos 8 :=
    mem_fareyPos_iff.mpr ⟨Rat.mem_fareyFinset.mpr
      ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩
  have hf38 : (3 / 8 : ℚ) ∈ fareyPos 8 :=
    mem_fareyPos_iff.mpr ⟨Rat.mem_fareyFinset.mpr
      ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩
  have hf27 : (2 / 7 : ℚ) ∈ fareyPos 8 :=
    mem_fareyPos_iff.mpr ⟨Rat.mem_fareyFinset.mpr
      ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩
  have hcons1 : IsConsecutiveFareyPos 8 (1 / 3) (3 / 8) :=
    (isConsecutiveFareyPos_iff_det_and_den_sum hf13 hf38).mpr ⟨by norm_num, by norm_num⟩
  have hcons2 : IsConsecutiveFareyPos 8 (2 / 7) (1 / 3) :=
    (isConsecutiveFareyPos_iff_det_and_den_sum hf27 hf13).mpr ⟨by norm_num, by norm_num⟩
  exact ⟨ρ, ζ, by omega, hρ.1, rfl, hmem, him, hnorm ▸ hρ.1.1, hnorm ▸ hρ.1.2,
    hcons1, by norm_num, hcons2, by norm_num⟩

/-- Unconditional non-vacuity witness for `ExtremalPolygonSpec`: at angle `θ = 5 * π / 7`
and order `8`, the extremal boundary point `ζ = radialMax 8 θ * exp (θ * I)` satisfies
`ExtremalPolygonSpec N ζ` for the minimal vertex count `N ∈ [4, 8]`. -/
theorem extremalPolygonSpec_nonvacuity_witness :
    ∃ (N : ℕ) (ζ : ℂ), 4 ≤ N ∧ N ≤ 8 ∧ ExtremalPolygonSpec N ζ := by
  classical
  let θ : ℝ := 5 * Real.pi / 7
  have hpi := Real.pi_pos
  have h2pi := Real.two_pi_pos
  have hθ : θ ∈ Set.Icc 0 Real.pi := ⟨by dsimp [θ]; positivity, by dsimp [θ]; linarith⟩
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_pi : θ < Real.pi := by dsimp [θ]; linarith
  have hx_eq : θ / (2 * Real.pi) = (5 / 14 : ℝ) := by
    dsimp [θ]; field_simp [hpi.ne']; ring
  have hθ_eq : θ = 2 * Real.pi * (5 / 14 : ℝ) := by
    dsimp [θ]; ring
  have hmem8 : ∀ r ∈ fareyPos 8, (r : ℝ) ≠ θ / (2 * Real.pi) := by
    intro r hr hrx
    have hreq : (r : ℝ) = ((5 / 14 : ℚ) : ℝ) := by rw [hrx, hx_eq]; norm_num
    have hr5 : r = 5 / 14 := Rat.cast_injective hreq
    have hden : r.den ≤ 8 := (Rat.mem_fareyFinset.mp (mem_fareyPos_iff.mp hr).1).2
    rw [hr5] at hden
    norm_num at hden
  have hf13 : (1 / 3 : ℚ) ∈ fareyPos (5 - 1) :=
    mem_fareyPos_iff.mpr ⟨Rat.mem_fareyFinset.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩,
      by norm_num⟩
  have hf12 : (1 / 2 : ℚ) ∈ fareyPos (5 - 1) :=
    mem_fareyPos_iff.mpr ⟨Rat.mem_fareyFinset.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩,
      by norm_num⟩
  have hcons : IsConsecutiveFareyPos (5 - 1) (1 / 3) (1 / 2) :=
    (isConsecutiveFareyPos_iff_det_and_den_sum hf13 hf12).mpr ⟨by norm_num, by norm_num⟩
  have hmed_eq : (Rat.mediant (1 / 3 : ℚ) (1 / 2 : ℚ) : ℝ) = 2 / 5 := by
    have hq := congrArg (Rat.cast (K := ℝ)) (Rat.mediant (1 / 3 : ℚ) (1 / 2 : ℚ)).num_div_den
    rw [Rat.cast_div, hcons.1.mediant_num, hcons.1.mediant_den] at hq
    rw [← hq]
    norm_num
  have hR3_lt_R8 : radialMax 3 θ < radialMax 8 θ := by
    have h1 := radialMax_three_le_candidateModulus_four hθ
    have h2 : candidateModulus 4 θ < candidateModulus 5 θ := by
      rw [hθ_eq]
      exact candidateModulus_positive_mediant (by norm_num) hcons (by norm_num)
        (Or.inl ⟨by norm_num, by rw [hmed_eq]; norm_num⟩)
    have h3 : candidateModulus 5 θ ≤ candidateModulus 8 θ :=
      candidateModulus_le_of_le (by omega) (by omega) hθ
    have h4 : candidateModulus 8 θ = radialMax 8 θ :=
      (radialMax_eq_candidateModulus (by omega) hθ).symm
    linarith
  let R : ℝ := radialMax 8 θ
  let ζ : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hR_pos : 0 < R := lt_of_le_of_lt (radialMax_nonneg 3 θ) hR3_lt_R8
  have hζ_mem : ζ ∈ karpelevicSet 8 := radialMax_mul_exp_mem_karpelevicSet (by omega) θ
  have hζ_norm : ‖ζ‖ = R := by
    simp [ζ, Complex.norm_exp_ofReal_mul_I, Real.norm_of_nonneg hR_pos.le]
  have hζ_im : ζ.im ≠ 0 := by
    have him : ζ.im = R * Real.sin θ := by
      simp [ζ, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
    rw [him]
    exact (mul_pos hR_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi)).ne'
  have hζ_lt_one : ‖ζ‖ < 1 := by
    rw [hζ_norm]
    refine lt_of_le_of_ne (radialMax_le_one 8 θ) fun hR1 ↦ ?_
    have hnorm1 : ‖ζ‖ = 1 := by rw [hζ_norm, hR1]
    obtain ⟨l, hl1, hl8, hζl⟩ :=
      (mem_karpelevicSet_of_norm_eq_one_iff (by omega) hnorm1).mp hζ_mem
    have hexp1 : Complex.exp (((l : ℝ) * θ : ℝ) * Complex.I) = 1 := by
      have hpow : ζ ^ l = Complex.exp (((l : ℝ) * θ : ℝ) * Complex.I) := by
        dsimp only [ζ]
        rw [hR1, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rwa [← hpow]
    obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.mp hexp1
    have him : (l : ℝ) * θ = (a : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im ha
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat] at h
      simpa [mul_assoc] using h
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
    have hx_rat : (((a : ℚ) / (l : ℚ) : ℚ) : ℝ) = θ / (2 * Real.pi) := by
      push_cast; field_simp [h2pi.ne', hl_pos.ne']; linarith
    have hq_nn : (0 : ℚ) ≤ (a : ℚ) / (l : ℚ) := by
      exact_mod_cast (hx_rat.symm ▸ div_nonneg hθ.1 h2pi.le :
        0 ≤ (((a : ℚ) / (l : ℚ) : ℚ) : ℝ))
    have hq_half : (a : ℚ) / (l : ℚ) ≤ 1 / 2 := by
      have h1 : (((a : ℚ) / (l : ℚ) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
        rw [hx_rat, hx_eq]; norm_num
      exact_mod_cast h1
    have hden_le : ((a : ℚ) / (l : ℚ)).den ≤ 8 := by
      have hd : ((a : ℚ) / (l : ℚ)).den ∣ l :=
        Int.ofNat_dvd.mp (by simpa [Rat.divInt_eq_div] using Rat.den_dvd a (l : ℤ))
      exact (Nat.le_of_dvd hl1 hd).trans hl8
    exact hmem8 ((a : ℚ) / (l : ℚ))
      (mem_fareyPos_iff.mpr ⟨Rat.mem_fareyFinset.mpr
        ⟨⟨hq_nn, hq_half.trans (by norm_num)⟩, hden_le⟩, hq_half⟩) hx_rat
  have hex : ∃ m, ζ ∈ karpelevicSet m := ⟨8, hζ_mem⟩
  let k : ℕ := Nat.find hex
  have hk_mem : ζ ∈ karpelevicSet k := Nat.find_spec hex
  have hk8 : k ≤ 8 := Nat.find_le hζ_mem
  have hk_min : ∀ m < k, ζ ∉ karpelevicSet m := fun m hm ↦ Nat.find_min hex hm
  have hk3 : 3 ≤ k := by
    by_contra hlt
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with hk0 | hk1 | hk2
    · rw [hk0, karpelevicSet_zero] at hk_mem; exact hk_mem
    · rw [hk1, karpelevicSet_one, Set.mem_singleton_iff] at hk_mem
      exact hζ_im (by simp [hk_mem])
    · rw [hk2, karpelevicSet_two] at hk_mem
      exact hζ_im hk_mem.1
  have hRk_eq : radialMax k θ = R := by
    refine le_antisymm ?_ ?_
    · rw [radialMax_def]
      refine Real.sSup_le ?_ hR_pos.le
      rintro r ⟨hr0, hrm⟩
      exact (mem_karpelevicSet_iff_le_radialMax (by omega) hr0 θ).mp (karpelevicSet_mono hk8 hrm)
    · exact (mem_karpelevicSet_iff_le_radialMax (by omega) hR_pos.le θ).mp hk_mem
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have hk_eq3 : k = 3 := by omega
    rw [hk_eq3] at hRk_eq
    exact hR3_lt_R8.ne hRk_eq
  refine ⟨k, ζ, hk4, hk8, hζ_im, by rwa [hζ_norm], hζ_lt_one, ?_, ?_, ?_⟩
  · obtain ⟨P, hnt, hpoly, hinv, hcard⟩ :=
      (mem_karpelevicSet_iff_exists_polytope (by omega : 2 ≤ k)).mp hk_mem
    have h0_int := zero_mem_interior_of_nonreal_polytope hζ_im
      (by rwa [hζ_norm]) hζ_lt_one.le hnt hpoly hinv
    have hint : (interior P).Nonempty := ⟨0, h0_int⟩
    have hkeq : (P.extremePoints ℝ).ncard = k := by
      refine le_antisymm hcard ?_
      by_contra hlt; rw [not_le] at hlt
      have h3le := three_le_ncard_of_nonempty_interior hpoly hint
      exact hk_min _ hlt
        ((mem_karpelevicSet_iff_exists_polytope
          (by omega : 2 ≤ (P.extremePoints ℝ).ncard)).mpr
          ⟨P, hnt, hpoly, hinv, le_rfl⟩)
    exact ⟨P, hpoly, hint, hinv, hkeq⟩
  · intro P hpoly hint hinv
    have h3le := three_le_ncard_of_nonempty_interior hpoly hint
    by_contra hlt; rw [not_le] at hlt
    exact hk_min _ hlt
      ((mem_karpelevicSet_iff_exists_polytope
        (by omega : 2 ≤ (P.extremePoints ℝ).ncard)).mpr
        ⟨P, nontrivial_of_nonempty_interior hint, hpoly, hinv, le_rfl⟩)
  · intro t ht P hnt hpoly hinv
    by_contra hle; rw [not_lt] at hle
    have htζ_mem : ((t : ℂ) * ζ) ∈ karpelevicSet 8 :=
      karpelevicSet_mono hk8
        ((mem_karpelevicSet_iff_exists_polytope (by omega : 2 ≤ k)).mpr ⟨P, hnt, hpoly, hinv, hle⟩)
    have htζ_eq : ((t : ℂ) * ζ) = ((t * R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp only [ζ]; push_cast; ring
    rw [htζ_eq] at htζ_mem
    have htr_le : t * R ≤ R :=
      (mem_karpelevicSet_iff_le_radialMax (by omega)
        (mul_nonneg (by linarith) hR_pos.le) θ).mp htζ_mem
    nlinarith

end Papers.arxiv_2609_26058

