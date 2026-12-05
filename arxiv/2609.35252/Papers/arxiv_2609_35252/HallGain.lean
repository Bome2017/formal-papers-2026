module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Laniewski, K. Müller, "Weak Hall's
   conjecture, approximation gains, and continued fractions", arXiv:2609.35252,
   https://arxiv.org/abs/2609.35252. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_35252/README.md.
-/

public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2609_35252.Solutions

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Weak Hall as a Bound on the Approximation Gain

Formalizes §3 of arXiv:2609.35252 (*Weak Hall's conjecture, approximation
gains, and continued fractions* by R. Laniewski and K. Müller).

## Main declarations

* `Papers.arxiv_2609_35252.gamma`: the exponent map $\gamma(\kappa) = 3/\kappa - 5/2$, with
  monotonicity on $[6/11, 6/5)$, special values, and the critical bijection from $[0, 3)$ onto
  $(6/11, 6/5]$.
* `Papers.arxiv_2609_35252.approxGain_gt_six_div_eleven`: universal floor $G_a > 6/11$ for
  every solution, together with `finite_of_lt_six_div_eleven`.
* `Papers.arxiv_2609_35252.prop_kappa_a`, `prop_kappa_b`, `prop_kappa_equiv`: quantitative
  equivalence between finiteness of $\{s \in \mathcal S \mid |k| < x^{\gamma(\kappa) - \delta}\}$
  and finiteness of $\{s \in \mathcal S \mid G_a > \kappa + \varepsilon\}$.
* `Papers.arxiv_2609_35252.hallGain_equiv`, `weakHallConjecture_iff_approxGain`: equivalence
  between Weak Hall's conjecture and finiteness of $\{s \mid G_a > 1 + \varepsilon\}$.
* `Papers.arxiv_2609_35252.sol_neg_cube_add_one`, `three_quarters_optimal`: explicit family
  $(n, 1, 1 - n^3)$ with $G_a \to 3/4$ proving optimality of $3/4$ in part (b).
* `Papers.arxiv_2609_35252.tendsto_approxGain_of_tendsto_hallExponent`, plus non-example
  witnesses for $(2, 3, 1)$ and $(n, 1, 1 - n^3)$.

## Source correspondence

* `arXiv:2609.35252` (`Laniewski_Muller_hall_approximation_gain_Sep28_2026`):
  * `\label{eq:gamma}`, `\label{eq:gain-floor}` (§3): `gamma`, `gamma_def`, `gamma_one`,
    `gamma_six_div_eleven`, `gamma_six_div_five`, `gamma_strictAntiOn`,
    `approxGain_gt_six_div_eleven`, `finite_of_lt_six_div_eleven`.
  * `\label{prop:kappa}` (§3): `prop_kappa_a`, `prop_kappa_b`, `prop_kappa_equiv`.
  * `\label{thm:hallgain}` (§3): `hallGain_equiv`, `weakHallConjecture_iff_approxGain`.
  * `\label{rem:threequarters}` (§3): `sol_neg_cube_add_one`,
    `tendsto_approxGain_sol_neg_cube_add_one`, `three_quarters_optimal`.
  * `\label{rem:critical}` (§3): `critical_bijOn`, `gamma_bijOn`,
    `tendsto_approxGain_of_tendsto_hallExponent`, `sol_two_three_one_hallExponent`,
    `sol_two_three_one_approxGain_ne`, `tendsto_hallExponent_sol_neg_cube_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35252

/-! ### The critical exponent map $\gamma(\kappa) = 3/\kappa - 5/2$ -/

/-- The critical exponent function $\gamma(\kappa) = 3/\kappa - 5/2$ linking approximation gains
$\kappa \in [6/11, 6/5)$ to Hall exponents $\gamma(\kappa) \in (0, 3]$. -/
noncomputable def gamma (κ : ℝ) : ℝ :=
  3 / κ - 5 / 2

/-- Definitional unfolding of `gamma`. -/
theorem gamma_def (κ : ℝ) : gamma κ = 3 / κ - 5 / 2 := (rfl)

/-- Value $\gamma(1) = 1/2$. -/
@[simp]
theorem gamma_one : gamma 1 = 1 / 2 := by
  rw [gamma_def]
  norm_num

/-- Value $\gamma(6/11) = 3$. -/
@[simp]
theorem gamma_six_div_eleven : gamma (6 / 11) = 3 := by
  rw [gamma_def]
  norm_num

/-- Value $\gamma(6/5) = 0$. -/
@[simp]
theorem gamma_six_div_five : gamma (6 / 5) = 0 := by
  rw [gamma_def]
  norm_num

/-- Value $\gamma(3/4) = 3/2$. -/
@[simp]
theorem gamma_three_quarters : gamma (3 / 4) = 3 / 2 := by
  rw [gamma_def]
  norm_num

/-- `gamma` is strictly antitone on $(0, \infty)$. -/
theorem gamma_strictAntiOn_Ioi : StrictAntiOn gamma (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [gamma_def, gamma_def]
  have hdiv : 3 / b < 3 / a := div_lt_div_of_pos_left (by norm_num) ha hab
  linarith

/-- `gamma` is strictly decreasing on $[6/11, 6/5)$. -/
theorem gamma_strictAntiOn : StrictAntiOn gamma (Set.Ico (6 / 11) (6 / 5)) :=
  gamma_strictAntiOn_Ioi.mono (fun _ h ↦ lt_of_lt_of_le (by norm_num) h.1)

/-- `gamma` is antitone on $[6/11, 6/5)$. -/
theorem gamma_antitoneOn : AntitoneOn gamma (Set.Ico (6 / 11) (6 / 5)) :=
  gamma_strictAntiOn.antitoneOn

/-- Positivity $0 < \gamma(\kappa)$ for $\kappa \in [6/11, 6/5)$. -/
theorem gamma_pos_of_mem_Ico {κ : ℝ} (hκ : κ ∈ Set.Ico (6 / 11) (6 / 5)) : 0 < gamma κ := by
  rw [← gamma_six_div_five]
  exact gamma_strictAntiOn_Ioi (lt_of_lt_of_le (by norm_num) hκ.1) (by norm_num) hκ.2

/-- Nonnegativity $0 \le \gamma(\kappa)$ for $\kappa \in (6/11, 6/5]$. -/
theorem gamma_nonneg_of_mem_Ioc {κ : ℝ} (hκ : κ ∈ Set.Ioc (6 / 11) (6 / 5)) : 0 ≤ gamma κ := by
  rcases eq_or_lt_of_le hκ.2 with rfl | hlt
  · simp
  · exact (gamma_pos_of_mem_Ico ⟨hκ.1.le, hlt⟩).le

/-- Upper bound $\gamma(\kappa) \le 3$ for $\kappa \in [6/11, 6/5)$. -/
theorem gamma_le_three_of_mem_Ico {κ : ℝ} (hκ : κ ∈ Set.Ico (6 / 11) (6 / 5)) : gamma κ ≤ 3 := by
  rw [← gamma_six_div_eleven]
  exact gamma_antitoneOn ⟨le_rfl, by norm_num⟩ hκ hκ.1

/-- Strict upper bound $\gamma(\kappa) < 3$ for $\kappa \in (6/11, 6/5]$. -/
theorem gamma_lt_three_of_mem_Ioc {κ : ℝ} (hκ : κ ∈ Set.Ioc (6 / 11) (6 / 5)) : gamma κ < 3 := by
  rw [← gamma_six_div_eleven]
  exact gamma_strictAntiOn_Ioi (by norm_num) (lt_trans (by norm_num) hκ.1) hκ.1

/-- Limit $\gamma(\kappa) \to 0$ as $\kappa \to 6/5$. -/
theorem tendsto_gamma_six_div_five : Filter.Tendsto gamma (nhds (6 / 5)) (nhds 0) := by
  have heq : (0 : ℝ) = 3 / (6 / 5) - 5 / 2 := by norm_num
  rw [heq, show gamma = fun κ : ℝ ↦ 3 / κ - 5 / 2 from funext gamma_def]
  exact (tendsto_const_nhds.div Filter.tendsto_id (by norm_num)).sub tendsto_const_nhds

/-- Left-inverse identity $\gamma(3 / (5/2 + c)) = c$ for all $c \in \mathbb{R}$. -/
theorem gamma_three_div (c : ℝ) : gamma (3 / (5 / 2 + c)) = c := by
  by_cases h : 5 / 2 + c = 0
  · have hc : c = -(5 / 2) := by linarith
    subst hc
    norm_num [gamma_def]
  · rw [gamma_def]
    field_simp
    ring

/-- Right-inverse identity $3 / (5/2 + \gamma(\kappa)) = \kappa$ whenever $\kappa \ne 0$. -/
theorem three_div_five_halves_add_gamma {κ : ℝ} (hκ : κ ≠ 0) :
    3 / (5 / 2 + gamma κ) = κ := by
  rw [gamma_def]
  field_simp
  ring

/-- Mapping property of $c \mapsto 3/(5/2 + c)$ from $[0, 3)$ into $(6/11, 6/5]$. -/
theorem critical_mapsTo :
    Set.MapsTo (fun c : ℝ ↦ 3 / (5 / 2 + c)) (Set.Ico 0 3) (Set.Ioc (6 / 11) (6 / 5)) := by
  intro c hc
  have h1 : (0 : ℝ) < 5 / 2 + c := by linarith [hc.1]
  have h2 : 5 / 2 + c < 11 / 2 := by linarith [hc.2]
  have h3 : (5 / 2 : ℝ) ≤ 5 / 2 + c := by linarith [hc.1]
  refine ⟨?_, ?_⟩
  · have hlt : 3 / (11 / 2 : ℝ) < 3 / (5 / 2 + c) :=
      div_lt_div_of_pos_left (by norm_num) h1 h2
    linarith
  · have hle : 3 / (5 / 2 + c) ≤ 3 / (5 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
    linarith

/-- Mapping property of $\gamma$ from $(6/11, 6/5]$ into $[0, 3)$. -/
theorem gamma_mapsTo : Set.MapsTo gamma (Set.Ioc (6 / 11) (6 / 5)) (Set.Ico 0 3) :=
  fun _ hκ ↦ ⟨gamma_nonneg_of_mem_Ioc hκ, gamma_lt_three_of_mem_Ioc hκ⟩

/-- The map $c \mapsto 3 / (5/2 + c)$ is a bijection from $[0, 3)$ onto $(6/11, 6/5]$. -/
theorem critical_bijOn :
    Set.BijOn (fun c : ℝ ↦ 3 / (5 / 2 + c)) (Set.Ico 0 3) (Set.Ioc (6 / 11) (6 / 5)) := by
  refine ⟨critical_mapsTo, ?_, ?_⟩
  · intro c₁ _ c₂ _ h
    have h' := congrArg gamma h
    rwa [gamma_three_div, gamma_three_div] at h'
  · intro κ hκ
    refine ⟨gamma κ, gamma_mapsTo hκ, three_div_five_halves_add_gamma ?_⟩
    linarith [hκ.1]

/-- `gamma` is a bijection from $(6/11, 6/5]$ onto $[0, 3)$, inverse to $c \mapsto 3/(5/2 + c)$. -/
theorem gamma_bijOn : Set.BijOn gamma (Set.Ioc (6 / 11) (6 / 5)) (Set.Ico 0 3) := by
  refine ⟨gamma_mapsTo, ?_, ?_⟩
  · intro κ₁ hκ₁ κ₂ hκ₂ h
    have hne₁ : κ₁ ≠ 0 := by linarith [hκ₁.1]
    have hne₂ : κ₂ ≠ 0 := by linarith [hκ₂.1]
    have h' := congrArg (fun t ↦ 3 / (5 / 2 + t)) h
    rwa [three_div_five_halves_add_gamma hne₁, three_div_five_halves_add_gamma hne₂] at h'
  · intro c hc
    exact ⟨3 / (5 / 2 + c), critical_mapsTo hc, gamma_three_div c⟩

/-! ### The universal floor $G_a > 6/11$ -/

/-- Exact integer/natural polynomial form of $P < M^{11/6}$: $P^6 < M^{11}$ for every solution. -/
theorem P_pow_six_lt_M_pow_eleven (s : Solution) : s.P ^ 6 < s.M ^ 11 := by
  have hx3 : s.x ^ 3 ≤ (s.M : ℤ) := s.x_pow_three_le_M
  have hy2 : s.y ^ 2 ≤ (s.M : ℤ) := s.y_sq_le_M
  have hk : |s.k| < (s.M : ℤ) := s.abs_k_lt_M
  have hx3_pos : 0 < s.x ^ 3 := pow_pos s.x_pos 3
  have hy2_pos : 0 < s.y ^ 2 := pow_pos s.y_pos 2
  have hk_nonneg : 0 ≤ |s.k| := abs_nonneg s.k
  have hM_pos : 0 < (s.M : ℤ) := by exact_mod_cast (by have := s.two_le_M; omega : 0 < s.M)
  have hx6 : (s.x ^ 3) ^ 2 ≤ (s.M : ℤ) ^ 2 := pow_le_pow_left₀ hx3_pos.le hx3 2
  have hy6 : (s.y ^ 2) ^ 3 ≤ (s.M : ℤ) ^ 3 := pow_le_pow_left₀ hy2_pos.le hy2 3
  have hk6 : |s.k| ^ 6 < (s.M : ℤ) ^ 6 := pow_lt_pow_left₀ hk hk_nonneg (by norm_num)
  have hxy_pos : 0 < (s.x ^ 3) ^ 2 * (s.y ^ 2) ^ 3 :=
    mul_pos (pow_pos hx3_pos 2) (pow_pos hy2_pos 3)
  have hxy_le : (s.x ^ 3) ^ 2 * (s.y ^ 2) ^ 3 ≤ (s.M : ℤ) ^ 2 * (s.M : ℤ) ^ 3 :=
    mul_le_mul hx6 hy6 (pow_nonneg hy2_pos.le 3) (pow_nonneg hM_pos.le 2)
  have hZ : (s.P : ℤ) ^ 6 < (s.M : ℤ) ^ 11 := by
    calc (s.P : ℤ) ^ 6
        = (s.x * s.y * |s.k|) ^ 6 := by rw [Solution.P_coe_int]
      _ = ((s.x ^ 3) ^ 2 * (s.y ^ 2) ^ 3) * |s.k| ^ 6 := by ring
      _ ≤ ((s.M : ℤ) ^ 2 * (s.M : ℤ) ^ 3) * |s.k| ^ 6 :=
        mul_le_mul_of_nonneg_right hxy_le (pow_nonneg hk_nonneg 6)
      _ < ((s.M : ℤ) ^ 2 * (s.M : ℤ) ^ 3) * (s.M : ℤ) ^ 6 :=
        mul_lt_mul_of_pos_left hk6 (mul_pos (pow_pos hM_pos 2) (pow_pos hM_pos 3))
      _ = (s.M : ℤ) ^ 11 := by ring
  exact_mod_cast hZ

/-- Real exponent form $P < M^{11/6}$ for every solution. -/
theorem P_lt_M_rpow (s : Solution) : (s.P : ℝ) < (s.M : ℝ) ^ ((11 : ℝ) / 6) := by
  have hP_pos : (0 : ℝ) < (s.P : ℝ) := by exact_mod_cast (by have := s.two_le_P; omega : 0 < s.P)
  have hM_pos : (0 : ℝ) < (s.M : ℝ) := by exact_mod_cast (by have := s.two_le_M; omega : 0 < s.M)
  have hlt : (s.P : ℝ) ^ 6 < (s.M : ℝ) ^ 11 := by exact_mod_cast P_pow_six_lt_M_pow_eleven s
  have hlt_rpow : ((s.P : ℝ) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) <
      ((s.M : ℝ) ^ (11 : ℝ)) ^ ((1 : ℝ) / 6) := by
    refine Real.rpow_lt_rpow (by positivity) ?_ (by norm_num)
    simpa [Real.rpow_natCast] using hlt
  rw [← Real.rpow_mul hP_pos.le, ← Real.rpow_mul hM_pos.le] at hlt_rpow
  norm_num at hlt_rpow
  exact hlt_rpow

/-- Every solution satisfies the approximation gain lower bound $G_a > 6/11$. -/
theorem approxGain_gt_six_div_eleven (s : Solution) : (6 : ℝ) / 11 < s.approxGain := by
  have hP_pos : (0 : ℝ) < (s.P : ℝ) := by exact_mod_cast (by have := s.two_le_P; omega : 0 < s.P)
  have hlt : (s.P : ℝ) ^ 6 < (s.M : ℝ) ^ 11 := by exact_mod_cast P_pow_six_lt_M_pow_eleven s
  have hlog : Real.log ((s.P : ℝ) ^ 6) < Real.log ((s.M : ℝ) ^ 11) :=
    Real.log_lt_log (pow_pos hP_pos 6) hlt
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [Solution.approxGain_def, lt_div_iff₀ s.log_P_pos]
  linarith

/-- For any level $\kappa < 6/11$, the approximation gain tail hypothesis holds only for finite
sets $\mathcal S$ of solutions. -/
theorem finite_of_lt_six_div_eleven (S : Set Solution) {κ : ℝ} (hκ : κ < 6 / 11)
    (hGa : ∀ ε : ℝ, 0 < ε → {s ∈ S | κ + ε < s.approxGain}.Finite) : S.Finite := by
  have hε : 0 < 6 / 11 - κ := sub_pos.mpr hκ
  refine (hGa (6 / 11 - κ) hε).subset ?_
  intro s hs
  refine ⟨hs, ?_⟩
  have hgt := approxGain_gt_six_div_eleven s
  linarith

/-! ### Quantitative equivalence between Hall exponents and approximation gains -/

private def toTriple (s : Solution) : ℤ × ℤ × ℤ :=
  (s.x, s.y, s.k)

private lemma toTriple_injective : Function.Injective toTriple := fun _ _ hab ↦
  Solution.ext (congrArg Prod.fst hab) (congrArg (Prod.fst ∘ Prod.snd) hab)
    (congrArg (Prod.snd ∘ Prod.snd) hab)

private lemma finite_solutions_bounded_M (B : ℝ) :
    {s : Solution | (s.M : ℝ) ≤ B}.Finite := by
  let Bz : ℤ := ⌈B⌉
  have hbox : (Set.Icc (1 : ℤ) Bz ×ˢ (Set.Icc (1 : ℤ) Bz ×ˢ Set.Icc (-Bz) Bz)).Finite :=
    (Set.finite_Icc (1 : ℤ) Bz).prod ((Set.finite_Icc (1 : ℤ) Bz).prod (Set.finite_Icc (-Bz) Bz))
  refine (hbox.preimage toTriple_injective.injOn).subset ?_
  intro s hs
  change (s.M : ℝ) ≤ B at hs
  have hMz : (s.M : ℤ) ≤ Bz := by
    have hR : ((s.M : ℤ) : ℝ) ≤ (Bz : ℝ) := hs.trans (Int.le_ceil B)
    exact_mod_cast hR
  have hx_le : s.x ≤ s.x ^ 3 := le_self_pow₀ s.hx (by decide)
  have hy_le : s.y ≤ s.y ^ 2 := le_self_pow₀ s.hy (by decide)
  have hk_abs : |s.k| ≤ Bz := (s.abs_k_lt_M.le).trans hMz
  have hk_bounds : -Bz ≤ s.k ∧ s.k ≤ Bz := abs_le.1 hk_abs
  refine ⟨⟨s.hx, hx_le.trans (s.x_pow_three_le_M.trans hMz)⟩,
    ⟨s.hy, hy_le.trans (s.y_sq_le_M.trans hMz)⟩, hk_bounds⟩

private lemma finite_solutions_bounded_x_k (Bx Bk : ℝ) :
    {s : Solution | (s.x : ℝ) ≤ Bx ∧ ((|s.k| : ℤ) : ℝ) ≤ Bk}.Finite := by
  let Bxz : ℤ := ⌈Bx⌉
  let Bkz : ℤ := ⌈Bk⌉
  let Byz : ℤ := (max Bxz 0) ^ 3 + max Bkz 0
  have hbox : (Set.Icc (1 : ℤ) Bxz ×ˢ (Set.Icc (1 : ℤ) Byz ×ˢ Set.Icc (-Bkz) Bkz)).Finite :=
    (Set.finite_Icc (1 : ℤ) Bxz).prod
      ((Set.finite_Icc (1 : ℤ) Byz).prod (Set.finite_Icc (-Bkz) Bkz))
  refine (hbox.preimage toTriple_injective.injOn).subset ?_
  rintro s ⟨hxB, hkB⟩
  have hxz : s.x ≤ Bxz := by
    exact_mod_cast hxB.trans (Int.le_ceil Bx)
  have hkz : |s.k| ≤ Bkz := by
    exact_mod_cast hkB.trans (Int.le_ceil Bk)
  have hk_bounds : -Bkz ≤ s.k ∧ s.k ≤ Bkz := abs_le.1 hkz
  have hx3_le : s.x ^ 3 ≤ (max Bxz 0) ^ 3 :=
    pow_le_pow_left₀ s.x_pos.le (hxz.trans (le_max_left Bxz 0)) 3
  have hk_le : s.k ≤ max Bkz 0 := hk_bounds.2.trans (le_max_left Bkz 0)
  have hy_le : s.y ≤ Byz := by
    have hy_sq : s.y ≤ s.y ^ 2 := le_self_pow₀ s.hy (by decide)
    linarith [s.eq]
  exact ⟨⟨s.hx, hxz⟩, ⟨s.hy, hy_le⟩, hk_bounds⟩

/-- Proposition (a): for $\kappa \in [6/11, 6/5)$, if only finitely many solutions in $\mathcal S$
have $G_a > \kappa + \varepsilon$ for every $\varepsilon > 0$, then only finitely many solutions
in $\mathcal S$ satisfy $|k| < x^{\gamma(\kappa) - \delta}$ for every
$\delta \in (0, \gamma(\kappa))$. -/
theorem prop_kappa_a (S : Set Solution) {κ : ℝ} (hκ_lo : 6 / 11 ≤ κ) (hκ_hi : κ < 6 / 5)
    (hGa : ∀ ε : ℝ, 0 < ε → {s ∈ S | κ + ε < s.approxGain}.Finite) :
    ∀ δ ∈ Set.Ioo (0 : ℝ) (gamma κ),
      {s ∈ S | ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ (gamma κ - δ)}.Finite := by
  intro δ hδ
  set γ : ℝ := gamma κ
  have hγ_pos : 0 < γ := gamma_pos_of_mem_Ico ⟨hκ_lo, hκ_hi⟩
  have hγ_le : γ ≤ 3 := gamma_le_three_of_mem_Ico ⟨hκ_lo, hκ_hi⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by norm_num) hκ_lo
  have hsum_eq : 5 / 2 + γ = 3 / κ := by
    rw [show γ = gamma κ from rfl, gamma_def]
    ring
  have he_pos : 0 < γ - δ := sub_pos.mpr hδ.2
  have hden_pos : 0 < 5 / 2 + γ - δ := by linarith
  have hden_lt : 5 / 2 + γ - δ < 3 / κ := by linarith [hδ.1]
  set κ' : ℝ := 3 / (5 / 2 + γ - δ)
  have hκ_lt : κ < κ' := by
    have hlt : 3 / (3 / κ) < 3 / (5 / 2 + γ - δ) :=
      div_lt_div_of_pos_left (by norm_num) hden_pos hden_lt
    have hkk : 3 / (3 / κ) = κ := by field_simp
    rwa [hkk] at hlt
  set ε : ℝ := (κ' - κ) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    linarith
  have hκε_lt : κ + ε < κ' := by
    dsimp only [ε]
    linarith
  have hκε_pos : 0 < κ + ε := by linarith
  have hprod_lt : (κ + ε) * (5 / 2 + γ - δ) < 3 := by
    have hmul := mul_lt_mul_of_pos_right hκε_lt hden_pos
    have hκ'_mul : κ' * (5 / 2 + γ - δ) = 3 := div_mul_cancel₀ 3 hden_pos.ne'
    linarith
  set Δ : ℝ := 3 - (κ + ε) * (5 / 2 + γ - δ)
  have hΔ_pos : 0 < Δ := sub_pos.mpr hprod_lt
  set X₀ : ℝ := Real.exp ((κ + ε) * Real.log (Real.sqrt 2) / Δ)
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlog_sqrt2_pos : 0 < Real.log (Real.sqrt 2) := Real.log_pos hsqrt2_gt
  have hX₀_gt : 1 < X₀ := Real.one_lt_exp_iff.mpr (div_pos (mul_pos hκε_pos hlog_sqrt2_pos) hΔ_pos)
  refine ((finite_solutions_bounded_x_k X₀ ((max X₀ 1) ^ (γ - δ))).union
    (hGa ε hε_pos)).subset ?_
  rintro s ⟨hsS, hk_lt⟩
  rcases le_or_gt (s.x : ℝ) X₀ with hx_le | hx_gt
  · refine Or.inl ⟨hx_le, ?_⟩
    have hx_le_max : (s.x : ℝ) ≤ max X₀ 1 := hx_le.trans (le_max_left X₀ 1)
    have hx_nonneg : (0 : ℝ) ≤ (s.x : ℝ) := by exact_mod_cast s.x_pos.le
    exact hk_lt.le.trans (Real.rpow_le_rpow hx_nonneg hx_le_max he_pos.le)
  · refine Or.inr ⟨hsS, ?_⟩
    have hx1 : (1 : ℝ) ≤ (s.x : ℝ) := by exact_mod_cast s.hx
    have hx_pos : (0 : ℝ) < (s.x : ℝ) := by linarith
    have hx_gt_one : (1 : ℝ) < (s.x : ℝ) := hX₀_gt.trans hx_gt
    have hlogx_pos : 0 < Real.log (s.x : ℝ) := Real.log_pos hx_gt_one
    have hlogX₀ : (κ + ε) * Real.log (Real.sqrt 2) / Δ < Real.log (s.x : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos _) hx_gt
      rwa [Real.log_exp] at h
    have hΔ_bound : (κ + ε) * Real.log (Real.sqrt 2) < Δ * Real.log (s.x : ℝ) := by
      have h := (div_lt_iff₀ hΔ_pos).1 hlogX₀
      linarith
    have hk_lt_x3 : ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ 3 := by
      have hpow : (s.x : ℝ) ^ (γ - δ) ≤ (s.x : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
      linarith
    have hy_sq_le : (s.y : ℝ) ^ 2 ≤ 2 * (s.x : ℝ) ^ 3 := by
      have heq : (s.y : ℝ) ^ 2 = (s.x : ℝ) ^ 3 + (s.k : ℝ) := by exact_mod_cast s.eq
      have hk_le_abs : (s.k : ℝ) ≤ ((|s.k| : ℤ) : ℝ) := by exact_mod_cast le_abs_self s.k
      linarith
    have hy_le : (s.y : ℝ) ≤ Real.sqrt 2 * (s.x : ℝ) ^ ((3 : ℝ) / 2) := by
      have hrhs_nonneg : 0 ≤ Real.sqrt 2 * (s.x : ℝ) ^ ((3 : ℝ) / 2) := by positivity
      have hsq : (s.y : ℝ) ^ 2 ≤ (Real.sqrt 2 * (s.x : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have hxpow : ((s.x : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (s.x : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast ((s.x : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hx_pos.le]
          norm_num
        rw [hxpow]
        exact hy_sq_le
      have hy_nonneg : (0 : ℝ) ≤ (s.y : ℝ) := by exact_mod_cast s.y_pos.le
      exact (abs_of_nonneg hy_nonneg) ▸ (abs_of_nonneg hrhs_nonneg) ▸ (sq_le_sq.1 hsq)
    have hP_lt : (s.P : ℝ) < Real.sqrt 2 * (s.x : ℝ) ^ (5 / 2 + γ - δ) := by
      have hP_eq : (s.P : ℝ) = (s.x : ℝ) * (s.y : ℝ) * ((|s.k| : ℤ) : ℝ) := by
        exact_mod_cast s.P_coe_int
      have hxy_pos : 0 < (s.x : ℝ) * (Real.sqrt 2 * (s.x : ℝ) ^ ((3 : ℝ) / 2)) := by positivity
      have hstep1 : (s.x : ℝ) * (s.y : ℝ) * ((|s.k| : ℤ) : ℝ) ≤
          (s.x : ℝ) * (Real.sqrt 2 * (s.x : ℝ) ^ ((3 : ℝ) / 2)) * ((|s.k| : ℤ) : ℝ) := by
        have hk_pos : (0 : ℝ) < ((|s.k| : ℤ) : ℝ) := by exact_mod_cast s.abs_k_pos
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le hx_pos.le) hk_pos.le
      have hstep2 : (s.x : ℝ) * (Real.sqrt 2 * (s.x : ℝ) ^ ((3 : ℝ) / 2)) * ((|s.k| : ℤ) : ℝ) <
          (s.x : ℝ) * (Real.sqrt 2 * (s.x : ℝ) ^ ((3 : ℝ) / 2)) * (s.x : ℝ) ^ (γ - δ) :=
        mul_lt_mul_of_pos_left hk_lt hxy_pos
      have hpow_eq : (s.x : ℝ) * (Real.sqrt 2 * (s.x : ℝ) ^ ((3 : ℝ) / 2)) * (s.x : ℝ) ^ (γ - δ) =
          Real.sqrt 2 * (s.x : ℝ) ^ (5 / 2 + γ - δ) := by
        have hadd : (s.x : ℝ) * (s.x : ℝ) ^ ((3 : ℝ) / 2) * (s.x : ℝ) ^ (γ - δ) =
            (s.x : ℝ) ^ (5 / 2 + γ - δ) := by
          rw [mul_assoc, ← Real.rpow_add hx_pos]
          nth_rw 1 [← Real.rpow_one (s.x : ℝ)]
          rw [← Real.rpow_add hx_pos]
          congr 1
          ring
        calc (s.x : ℝ) * (Real.sqrt 2 * (s.x : ℝ) ^ ((3 : ℝ) / 2)) * (s.x : ℝ) ^ (γ - δ)
            = Real.sqrt 2 * ((s.x : ℝ) * (s.x : ℝ) ^ ((3 : ℝ) / 2) * (s.x : ℝ) ^ (γ - δ)) := by
                ring
          _ = Real.sqrt 2 * (s.x : ℝ) ^ (5 / 2 + γ - δ) := by rw [hadd]
      rw [hP_eq]
      exact (hstep1.trans_lt hstep2).trans_eq hpow_eq
    have hP_pos : (0 : ℝ) < (s.P : ℝ) := by exact_mod_cast (by have := s.two_le_P; omega : 0 < s.P)
    have hlogP_lt : Real.log (s.P : ℝ) <
        Real.log (Real.sqrt 2) + (5 / 2 + γ - δ) * Real.log (s.x : ℝ) := by
      have h := Real.log_lt_log hP_pos hP_lt
      rwa [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hx_pos _).ne',
        Real.log_rpow hx_pos] at h
    have hlogM_ge : 3 * Real.log (s.x : ℝ) ≤ Real.log (s.M : ℝ) := by
      have hx3_le : (s.x : ℝ) ^ 3 ≤ (s.M : ℝ) := by exact_mod_cast s.x_pow_three_le_M
      have h := Real.log_le_log (pow_pos hx_pos 3) hx3_le
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    have hmul : (κ + ε) * Real.log (s.P : ℝ) < Real.log (s.M : ℝ) := by
      calc (κ + ε) * Real.log (s.P : ℝ)
          < (κ + ε) * (Real.log (Real.sqrt 2) + (5 / 2 + γ - δ) * Real.log (s.x : ℝ)) :=
            mul_lt_mul_of_pos_left hlogP_lt hκε_pos
        _ = (κ + ε) * Real.log (Real.sqrt 2) +
              ((κ + ε) * (5 / 2 + γ - δ)) * Real.log (s.x : ℝ) := by ring
        _ < Δ * Real.log (s.x : ℝ) + ((κ + ε) * (5 / 2 + γ - δ)) * Real.log (s.x : ℝ) := by
            linarith
        _ = 3 * Real.log (s.x : ℝ) := by
            simp only [Δ]
            ring
        _ ≤ Real.log (s.M : ℝ) := hlogM_ge
    rw [Solution.approxGain_def, lt_div_iff₀ s.log_P_pos]
    exact hmul

/-- Helper bound for the large-`|k|` regime in `prop_kappa_b`: if `2 * |k| ≥ M`, then
`8 * P^3 ≥ M^4`. -/
private lemma eight_P_cube_ge_M_pow_four (s : Solution) (hkM : (s.M : ℤ) ≤ 2 * |s.k|) :
    (s.M : ℤ) ^ 4 ≤ 8 * (s.P : ℤ) ^ 3 := by
  have hM_nonneg : 0 ≤ (s.M : ℤ) := by exact_mod_cast Nat.zero_le s.M
  have hP_nonneg : 0 ≤ (s.P : ℤ) := by exact_mod_cast Nat.zero_le s.P
  have h1M : 1 ≤ (s.M : ℤ) := by exact_mod_cast (by have := s.two_le_M; omega : 1 ≤ s.M)
  have hP_eq : (s.P : ℤ) = s.x * s.y * |s.k| := s.P_coe_int
  have hM_eq : (s.M : ℤ) = max (s.x ^ 3) (s.y ^ 2) := s.M_coe_int
  rcases le_total (s.x ^ 3) (s.y ^ 2) with hxy | hyx
  · have hM_y2 : (s.M : ℤ) = s.y ^ 2 := by rw [hM_eq, max_eq_right hxy]
    have h2P : s.y * (s.M : ℤ) ≤ 2 * (s.P : ℤ) := by
      have hyk : s.y * (s.M : ℤ) ≤ s.y * (2 * |s.k|) := mul_le_mul_of_nonneg_left hkM s.y_pos.le
      have h1P : s.y * |s.k| ≤ (s.P : ℤ) := by
        rw [hP_eq]
        have : 1 * (s.y * |s.k|) ≤ s.x * (s.y * |s.k|) :=
          mul_le_mul_of_nonneg_right s.hx (mul_nonneg s.y_pos.le (abs_nonneg _))
        linarith
      linarith
    have hsq : (s.M : ℤ) ^ 3 ≤ 4 * (s.P : ℤ) ^ 2 := by
      have h2 := pow_le_pow_left₀ (mul_nonneg s.y_pos.le hM_nonneg) h2P 2
      have hlhs : (s.y * (s.M : ℤ)) ^ 2 = (s.M : ℤ) ^ 3 := by
        calc (s.y * (s.M : ℤ)) ^ 2 = s.y ^ 2 * (s.M : ℤ) ^ 2 := by ring
          _ = (s.M : ℤ) * (s.M : ℤ) ^ 2 := by rw [← hM_y2]
          _ = (s.M : ℤ) ^ 3 := by ring
      linarith [h2, hlhs]
    have h6 : (s.M : ℤ) ^ 9 ≤ 64 * (s.P : ℤ) ^ 6 := by
      have h3 := pow_le_pow_left₀ (pow_nonneg hM_nonneg 3) hsq 3
      have hrhs : (4 * (s.P : ℤ) ^ 2) ^ 3 = 64 * (s.P : ℤ) ^ 6 := by ring
      have hpow9 : ((s.M : ℤ) ^ 3) ^ 3 = (s.M : ℤ) ^ 9 := by ring
      linarith [h3, hrhs, hpow9]
    have h8 : ((s.M : ℤ) ^ 4) ^ 2 ≤ (8 * (s.P : ℤ) ^ 3) ^ 2 := by
      have hm9 : (s.M : ℤ) ^ 8 ≤ (s.M : ℤ) ^ 9 := by
        have h8nn : 0 ≤ (s.M : ℤ) ^ 8 := pow_nonneg hM_nonneg 8
        calc (s.M : ℤ) ^ 8 = (s.M : ℤ) ^ 8 * 1 := (mul_one _).symm
          _ ≤ (s.M : ℤ) ^ 8 * (s.M : ℤ) := mul_le_mul_of_nonneg_left h1M h8nn
          _ = (s.M : ℤ) ^ 9 := by ring
      have hleft : ((s.M : ℤ) ^ 4) ^ 2 = (s.M : ℤ) ^ 8 := by ring
      have hright : (8 * (s.P : ℤ) ^ 3) ^ 2 = 64 * (s.P : ℤ) ^ 6 := by ring
      linarith [h6, hm9, hleft, hright]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h8
  · have hM_x3 : (s.M : ℤ) = s.x ^ 3 := by rw [hM_eq, max_eq_left hyx]
    have h2P : s.x * (s.M : ℤ) ≤ 2 * (s.P : ℤ) := by
      have hxk : s.x * (s.M : ℤ) ≤ s.x * (2 * |s.k|) := mul_le_mul_of_nonneg_left hkM s.x_pos.le
      have h1P : s.x * |s.k| ≤ (s.P : ℤ) := by
        rw [hP_eq]
        have : 1 * (s.x * |s.k|) ≤ s.y * (s.x * |s.k|) :=
          mul_le_mul_of_nonneg_right s.hy (mul_nonneg s.x_pos.le (abs_nonneg _))
        linarith
      linarith
    have h3 := pow_le_pow_left₀ (mul_nonneg s.x_pos.le hM_nonneg) h2P 3
    have hlhs : (s.x * (s.M : ℤ)) ^ 3 = (s.M : ℤ) ^ 4 := by
      calc (s.x * (s.M : ℤ)) ^ 3 = s.x ^ 3 * (s.M : ℤ) ^ 3 := by ring
        _ = (s.M : ℤ) * (s.M : ℤ) ^ 3 := by rw [← hM_x3]
        _ = (s.M : ℤ) ^ 4 := by ring
    linarith [h3, hlhs]

/-- Helper bound for the small-`|k|` regime in `prop_kappa_b`: if `2 * |k| < M`, then
`M < 2 * x^3`, `M < 2 * y^2`, and `M^5 * |k|^6 < 32 * P^6`. -/
private lemma small_k_bounds (s : Solution) (hkM : 2 * |s.k| < (s.M : ℤ)) :
    (s.M : ℤ) < 2 * s.x ^ 3 ∧ (s.M : ℤ) < 2 * s.y ^ 2 ∧
      (s.M : ℤ) ^ 5 * |s.k| ^ 6 < 32 * (s.P : ℤ) ^ 6 := by
  have hM_eq : (s.M : ℤ) = max (s.x ^ 3) (s.y ^ 2) := s.M_coe_int
  have hk_eq : s.k = s.y ^ 2 - s.x ^ 3 := by linarith [s.eq]
  have hM_pos : 0 < (s.M : ℤ) := by exact_mod_cast (by have := s.two_le_M; omega : 0 < s.M)
  have hx3_gt : (s.M : ℤ) < 2 * s.x ^ 3 := by
    rcases le_total (s.x ^ 3) (s.y ^ 2) with hxy | hyx
    · have hM_y2 : (s.M : ℤ) = s.y ^ 2 := by rw [hM_eq, max_eq_right hxy]
      have hk_nn : 0 ≤ s.k := by linarith
      have habs : |s.k| = s.k := abs_of_nonneg hk_nn
      linarith
    · have hM_x3 : (s.M : ℤ) = s.x ^ 3 := by rw [hM_eq, max_eq_left hyx]
      linarith
  have hy2_gt : (s.M : ℤ) < 2 * s.y ^ 2 := by
    rcases le_total (s.x ^ 3) (s.y ^ 2) with hxy | hyx
    · have hM_y2 : (s.M : ℤ) = s.y ^ 2 := by rw [hM_eq, max_eq_right hxy]
      linarith
    · have hM_x3 : (s.M : ℤ) = s.x ^ 3 := by rw [hM_eq, max_eq_left hyx]
      have hk_np : s.k ≤ 0 := by linarith
      have habs : |s.k| = -s.k := abs_of_nonpos hk_np
      linarith
  refine ⟨hx3_gt, hy2_gt, ?_⟩
  have h2x3_pow : (s.M : ℤ) ^ 2 < (2 * s.x ^ 3) ^ 2 :=
    pow_lt_pow_left₀ hx3_gt hM_pos.le (by norm_num)
  have h2y2_pow : (s.M : ℤ) ^ 3 < (2 * s.y ^ 2) ^ 3 :=
    pow_lt_pow_left₀ hy2_gt hM_pos.le (by norm_num)
  have hM5 : (s.M : ℤ) ^ 5 < 32 * s.x ^ 6 * s.y ^ 6 := by
    have hmul : (s.M : ℤ) ^ 2 * (s.M : ℤ) ^ 3 < (2 * s.x ^ 3) ^ 2 * (2 * s.y ^ 2) ^ 3 :=
      mul_lt_mul'' h2x3_pow h2y2_pow (pow_nonneg hM_pos.le 2) (pow_nonneg hM_pos.le 3)
    have hlhs : (s.M : ℤ) ^ 2 * (s.M : ℤ) ^ 3 = (s.M : ℤ) ^ 5 := by ring
    have hrhs : (2 * s.x ^ 3) ^ 2 * (2 * s.y ^ 2) ^ 3 = 32 * s.x ^ 6 * s.y ^ 6 := by ring
    linarith [hmul, hlhs, hrhs]
  have hk6_pos : 0 < |s.k| ^ 6 := pow_pos s.abs_k_pos 6
  have hmul : (s.M : ℤ) ^ 5 * |s.k| ^ 6 < (32 * s.x ^ 6 * s.y ^ 6) * |s.k| ^ 6 :=
    mul_lt_mul_of_pos_right hM5 hk6_pos
  have hP6 : (32 * s.x ^ 6 * s.y ^ 6) * |s.k| ^ 6 = 32 * (s.P : ℤ) ^ 6 := by
    rw [s.P_coe_int]
    ring
  linarith [hmul, hP6]

/-- Proposition (b): for $\kappa \in [3/4, 6/5)$, if only finitely many solutions in $\mathcal S$
satisfy $|k| < x^{\gamma(\kappa) - \delta}$ for every $\delta \in (0, \gamma(\kappa))$, then
only finitely many solutions in $\mathcal S$ satisfy $G_a > \kappa + \varepsilon$ for every
$\varepsilon > 0$. -/
theorem prop_kappa_b (S : Set Solution) {κ : ℝ} (hκ_lo : 3 / 4 ≤ κ) (hκ_hi : κ < 6 / 5)
    (hHall : ∀ δ ∈ Set.Ioo (0 : ℝ) (gamma κ),
      {s ∈ S | ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ (gamma κ - δ)}.Finite) :
    ∀ ε : ℝ, 0 < ε → {s ∈ S | κ + ε < s.approxGain}.Finite := by
  intro ε hε
  set ε' : ℝ := min ε ((6 / 5 - κ) / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by linarith)
  have hκε'_lt : κ + ε' < 6 / 5 := by
    have : ε' ≤ (6 / 5 - κ) / 2 := min_le_right _ _
    linarith
  have hκε'_gt : 3 / 4 < κ + ε' := by linarith
  have hκε'_le : κ + ε' ≤ κ + ε := by
    have : ε' ≤ ε := min_le_left _ _
    linarith
  suffices hfin : {s ∈ S | κ + ε' < s.approxGain}.Finite from
    hfin.subset (fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hκε'_le hs.2⟩)
  -- Split `{s ∈ S | κ + ε' < s.approxGain}` into `2 * |k| ≥ M` and `2 * |k| < M`.
  have hden_pos : 0 < 4 * (κ + ε') - 3 := by linarith
  set M₀ : ℝ := Real.exp (3 * (κ + ε') * Real.log 2 / (4 * (κ + ε') - 3))
  have hκ_mem : κ ∈ Set.Ico (6 / 11) (6 / 5) := ⟨by linarith, hκ_hi⟩
  have hκε'_mem : κ + ε' ∈ Set.Ico (6 / 11) (6 / 5) := ⟨by linarith, hκε'_lt⟩
  have hγ_pos : 0 < gamma (κ + ε') := gamma_pos_of_mem_Ico hκε'_mem
  have hγ_lt : gamma (κ + ε') < gamma κ :=
    gamma_strictAntiOn hκ_mem hκε'_mem (by linarith)
  set δ : ℝ := (gamma κ - gamma (κ + ε')) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    linarith
  have hδ_lt : δ < gamma κ := by
    dsimp only [δ]
    linarith
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) (gamma κ) := ⟨hδ_pos, hδ_lt⟩
  set X₀ : ℝ := Real.exp ((1 / (κ + ε')) * Real.log 2 / δ)
  have hX₀_pos : 0 < X₀ := Real.exp_pos _
  have hfin_large : {s ∈ S | κ + ε' < s.approxGain ∧ (s.M : ℤ) ≤ 2 * |s.k|}.Finite := by
    refine (finite_solutions_bounded_M M₀).subset ?_
    rintro s ⟨_, hGa, hkM⟩
    change (s.M : ℝ) ≤ M₀
    have hM_pos : (0 : ℝ) < (s.M : ℝ) := by
      exact_mod_cast (by have := s.two_le_M; omega : 0 < s.M)
    have hP_pos : (0 : ℝ) < (s.P : ℝ) := by
      exact_mod_cast (by have := s.two_le_P; omega : 0 < s.P)
    have hpow : (s.M : ℝ) ^ 4 ≤ 8 * (s.P : ℝ) ^ 3 :=
      by exact_mod_cast eight_P_cube_ge_M_pow_four s hkM
    have hlog_pow : Real.log ((s.M : ℝ) ^ 4) ≤ Real.log (2 ^ 3 * (s.P : ℝ) ^ 3) := by
      refine Real.log_le_log (pow_pos hM_pos 4) ?_
      linarith
    rw [Real.log_pow, Real.log_mul (by norm_num) (pow_pos hP_pos 3).ne',
      Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    have hP_lt : (κ + ε') * Real.log (s.P : ℝ) < Real.log (s.M : ℝ) := by
      rwa [Solution.approxGain_def, lt_div_iff₀ s.log_P_pos] at hGa
    have h3logP : 3 * (κ + ε') * Real.log (s.P : ℝ) < 3 * Real.log (s.M : ℝ) := by linarith
    have h4logM : (κ + ε') * (4 * Real.log (s.M : ℝ) - 3 * Real.log 2) ≤
        3 * (κ + ε') * Real.log (s.P : ℝ) := by
      have := mul_le_mul_of_nonneg_left (by linarith : 4 * Real.log (s.M : ℝ) - 3 * Real.log 2 ≤
        3 * Real.log (s.P : ℝ)) (by linarith : 0 ≤ κ + ε')
      linarith
    have hM_log_lt : Real.log (s.M : ℝ) < 3 * (κ + ε') * Real.log 2 / (4 * (κ + ε') - 3) := by
      rw [lt_div_iff₀ hden_pos]
      linarith
    have hM_lt : (s.M : ℝ) < M₀ := by
      rw [← Real.log_lt_log_iff hM_pos (Real.exp_pos _), Real.log_exp]
      exact hM_log_lt
    exact hM_lt.le
  have hfin_small : {s ∈ S | κ + ε' < s.approxGain ∧ 2 * |s.k| < (s.M : ℤ)}.Finite := by
    refine ((finite_solutions_bounded_x_k X₀ (X₀ ^ 3)).union (hHall δ hδ_mem)).subset ?_
    rintro s ⟨hsS, hGa, hkM⟩
    obtain ⟨hx3_gt, -, hMP_lt⟩ := small_k_bounds s hkM
    rcases le_or_gt (s.x : ℝ) X₀ with hx_le | hx_gt
    · refine Or.inl ⟨hx_le, ?_⟩
      have hk_lt_x3 : ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ 3 := by
        have h1 : (2 : ℝ) * ((|s.k| : ℤ) : ℝ) < (s.M : ℝ) := by exact_mod_cast hkM
        have h2 : (s.M : ℝ) < 2 * (s.x : ℝ) ^ 3 := by exact_mod_cast hx3_gt
        linarith
      have hx_nonneg : (0 : ℝ) ≤ (s.x : ℝ) := by exact_mod_cast s.x_pos.le
      exact hk_lt_x3.le.trans (pow_le_pow_left₀ hx_nonneg hx_le 3)
    · refine Or.inr ⟨hsS, ?_⟩
      have hX₀_gt_one : 1 < X₀ :=
        Real.one_lt_exp_iff.mpr (div_pos (mul_pos (one_div_pos.mpr (by linarith))
          (Real.log_pos (by norm_num))) hδ_pos)
      have hx_gt_one : (1 : ℝ) < (s.x : ℝ) := hX₀_gt_one.trans hx_gt
      have hx_pos : (0 : ℝ) < (s.x : ℝ) := by linarith
      have hlogx_pos : 0 < Real.log (s.x : ℝ) := Real.log_pos hx_gt_one
      have hlog_x_gt : (1 / (κ + ε')) * Real.log 2 < δ * Real.log (s.x : ℝ) := by
        have h := Real.log_lt_log hX₀_pos hx_gt
        rw [Real.log_exp] at h
        have h' := (div_lt_iff₀ hδ_pos).1 h
        linarith
      have hM_pos : (0 : ℝ) < (s.M : ℝ) := by
        exact_mod_cast (by have := s.two_le_M; omega : 0 < s.M)
      have hk_pos : (0 : ℝ) < ((|s.k| : ℤ) : ℝ) := by exact_mod_cast s.abs_k_pos
      have hP_pos : (0 : ℝ) < (s.P : ℝ) := by
        exact_mod_cast (by have := s.two_le_P; omega : 0 < s.P)
      have hMP_real : (s.M : ℝ) ^ 5 * ((|s.k| : ℤ) : ℝ) ^ 6 < 2 ^ 5 * (s.P : ℝ) ^ 6 := by
        have h : (s.M : ℝ) ^ 5 * ((|s.k| : ℤ) : ℝ) ^ 6 < 32 * (s.P : ℝ) ^ 6 := by
          exact_mod_cast hMP_lt
        linarith
      have hlog_MP : Real.log ((s.M : ℝ) ^ 5 * ((|s.k| : ℤ) : ℝ) ^ 6) <
          Real.log (2 ^ 5 * (s.P : ℝ) ^ 6) :=
        Real.log_lt_log (mul_pos (pow_pos hM_pos 5) (pow_pos hk_pos 6)) hMP_real
      rw [Real.log_mul (pow_pos hM_pos 5).ne' (pow_pos hk_pos 6).ne',
        Real.log_mul (by norm_num) (pow_pos hP_pos 6).ne',
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
        show ((5 : ℕ) : ℝ) = 5 by norm_num,
        show ((6 : ℕ) : ℝ) = 6 by norm_num] at hlog_MP
      have hP_lt_M : Real.log (s.P : ℝ) < Real.log (s.M : ℝ) / (κ + ε') := by
        rw [Solution.approxGain_def, lt_div_iff₀ s.log_P_pos] at hGa
        exact (lt_div_iff₀ (by linarith)).2 (by linarith)
      have h6logk : 6 * Real.log ((|s.k| : ℤ) : ℝ) <
          5 * Real.log 2 + 2 * gamma (κ + ε') * Real.log (s.M : ℝ) := by
        have h2γ : 2 * gamma (κ + ε') = 6 / (κ + ε') - 5 := by
          rw [gamma_def]
          ring
        have h6P : 6 * Real.log (s.P : ℝ) < (6 / (κ + ε')) * Real.log (s.M : ℝ) := by
          calc 6 * Real.log (s.P : ℝ) < 6 * (Real.log (s.M : ℝ) / (κ + ε')) := by linarith
            _ = (6 / (κ + ε')) * Real.log (s.M : ℝ) := by ring
        calc 6 * Real.log ((|s.k| : ℤ) : ℝ)
            < 5 * Real.log 2 + 6 * Real.log (s.P : ℝ) - 5 * Real.log (s.M : ℝ) := by linarith
          _ < 5 * Real.log 2 + (6 / (κ + ε')) * Real.log (s.M : ℝ) -
                5 * Real.log (s.M : ℝ) := by linarith [h6P]
          _ = 5 * Real.log 2 + (6 / (κ + ε') - 5) * Real.log (s.M : ℝ) := by ring
          _ = 5 * Real.log 2 + 2 * gamma (κ + ε') * Real.log (s.M : ℝ) := by rw [← h2γ]
      have hM_lt_2x3 : Real.log (s.M : ℝ) < Real.log 2 + 3 * Real.log (s.x : ℝ) := by
        have h : (s.M : ℝ) < 2 * (s.x : ℝ) ^ 3 := by exact_mod_cast hx3_gt
        have hl := Real.log_lt_log hM_pos h
        rw [Real.log_mul (by norm_num) (pow_pos hx_pos 3).ne', Real.log_pow] at hl
        push_cast at hl
        exact hl
      have hlogk_lt : Real.log ((|s.k| : ℤ) : ℝ) <
          (1 / (κ + ε')) * Real.log 2 + gamma (κ + ε') * Real.log (s.x : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hM_lt_2x3 (by linarith : 0 < 2 * gamma (κ + ε'))
        have h52γ : 5 + 2 * gamma (κ + ε') = 6 / (κ + ε') := by
          rw [gamma_def]
          ring
        have h6_bound : 6 * Real.log ((|s.k| : ℤ) : ℝ) <
            6 * (1 / (κ + ε') * Real.log 2) + 6 * gamma (κ + ε') * Real.log (s.x : ℝ) := by
          calc 6 * Real.log ((|s.k| : ℤ) : ℝ)
              < 5 * Real.log 2 + 2 * gamma (κ + ε') * Real.log (s.M : ℝ) := h6logk
            _ < 5 * Real.log 2 +
                  2 * gamma (κ + ε') * (Real.log 2 + 3 * Real.log (s.x : ℝ)) := by
                linarith [hmul]
            _ = (5 + 2 * gamma (κ + ε')) * Real.log 2 +
                  6 * gamma (κ + ε') * Real.log (s.x : ℝ) := by
                ring
            _ = (6 / (κ + ε')) * Real.log 2 + 6 * gamma (κ + ε') * Real.log (s.x : ℝ) := by
                rw [h52γ]
            _ = 6 * (1 / (κ + ε') * Real.log 2) +
                  6 * gamma (κ + ε') * Real.log (s.x : ℝ) := by
                ring
        linarith
      have hlogk_rpow : Real.log ((|s.k| : ℤ) : ℝ) <
          Real.log ((s.x : ℝ) ^ (gamma κ - δ)) := by
        rw [Real.log_rpow hx_pos]
        have hγ_sub : gamma (κ + ε') = gamma κ - 2 * δ := by
          simp only [δ]
          ring
        rw [hγ_sub] at hlogk_lt
        linarith
      exact (Real.log_lt_log_iff hk_pos (Real.rpow_pos_of_pos hx_pos _)).1 hlogk_rpow
  refine (hfin_large.union hfin_small).subset ?_
  rintro s ⟨hsS, hGa⟩
  rcases le_or_gt (s.M : ℤ) (2 * |s.k|) with hkM | hkM
  · exact Or.inl ⟨hsS, hGa, hkM⟩
  · exact Or.inr ⟨hsS, hGa, hkM⟩

/-- Combined equivalence of `prop_kappa_a` and `prop_kappa_b` on $\kappa \in [3/4, 6/5)$. -/
theorem prop_kappa_equiv (S : Set Solution) {κ : ℝ} (hκ_lo : 3 / 4 ≤ κ) (hκ_hi : κ < 6 / 5) :
    (∀ δ ∈ Set.Ioo (0 : ℝ) (gamma κ),
      {s ∈ S | ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ (gamma κ - δ)}.Finite) ↔
    (∀ ε : ℝ, 0 < ε → {s ∈ S | κ + ε < s.approxGain}.Finite) :=
  ⟨prop_kappa_b S hκ_lo hκ_hi, prop_kappa_a S (by linarith) hκ_hi⟩

/-! ### Weak Hall's conjecture via approximation gains -/

/-- Equivalence between Weak Hall's exponent bound on $\mathcal S$ and the approximation gain
bound $G_a > 1 + \varepsilon$ on $\mathcal S$ ($\kappa = 1$). -/
theorem hallGain_equiv (S : Set Solution) :
    (∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      {s ∈ S | ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ)}.Finite) ↔
    (∀ ε : ℝ, 0 < ε → {s ∈ S | 1 + ε < s.approxGain}.Finite) := by
  have h := prop_kappa_equiv S (κ := 1) (by norm_num) (by norm_num)
  simpa [gamma_one] using h

/-- Equivalence between the canonical `PaperLib.Int.WeakHallConjecture` predicate and the
approximation gain threshold $1$: `PaperLib.Int.WeakHallConjecture` holds if and only if for every
$\varepsilon > 0$, only finitely many solutions satisfy $G_a > 1 + \varepsilon$. -/
theorem weakHallConjecture_iff_approxGain :
    PaperLib.Int.WeakHallConjecture ↔
      ∀ ε : ℝ, 0 < ε → {s : Solution | 1 + ε < s.approxGain}.Finite := by
  have hset_eq : ∀ δ : ℝ,
      toTriple '' {s ∈ (Set.univ : Set Solution) |
        ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ)} =
      {p : ℤ × ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.2 ≠ 0 ∧
        Int.IsBachetMordellPoint p.2.2 p.1 p.2.1 ∧
        ((|p.2.2| : ℤ) : ℝ) < (p.1 : ℝ) ^ ((1 / 2 : ℝ) - δ)} := by
    intro δ
    ext ⟨x, y, k⟩
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hlt, hs⟩
      obtain ⟨rfl, rfl, rfl⟩ : s.x = x ∧ s.y = y ∧ s.k = k := by
        simpa [toTriple] using hs
      exact ⟨s.hx, s.hy, s.hk, s.isBachetMordellPoint, hlt⟩
    · rintro ⟨hx, hy, hk, hbm, hlt⟩
      refine ⟨⟨x, y, k, hx, hy, hk, Int.isBachetMordellPoint_iff.1 hbm⟩, hlt, rfl⟩
  have hequiv := hallGain_equiv Set.univ
  have h_univ : ∀ ε : ℝ,
      {s ∈ (Set.univ : Set Solution) | 1 + ε < s.approxGain} =
        {s : Solution | 1 + ε < s.approxGain} := by
    intro ε
    ext s
    simp
  rw [PaperLib.Int.weakHallConjecture_iff_Ioo]
  constructor
  · intro H
    have hS : ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        {s ∈ (Set.univ : Set Solution) |
          ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ)}.Finite := by
      intro δ hδ
      refine Set.Finite.of_finite_image ?_ toTriple_injective.injOn
      rw [hset_eq δ]
      exact H δ hδ
    intro ε hε
    rw [← h_univ ε]
    exact hequiv.1 hS ε hε
  · intro H δ hδ
    have hS : ∀ ε : ℝ, 0 < ε → {s ∈ (Set.univ : Set Solution) | 1 + ε < s.approxGain}.Finite := by
      intro ε hε
      rw [h_univ ε]
      exact H ε hε
    rw [← hset_eq δ]
    exact (hequiv.2 hS δ hδ).image toTriple

/-! ### Optimality of $\kappa = 3/4$: the family $(n, 1, 1 - n^3)$ -/

/-- Explicit family $(x, y, k) = (n, 1, 1 - n^3)$ ($n \ge 2$) of Mordell solutions. -/
@[expose]
def sol_neg_cube_add_one (n : ℕ) (hn : 2 ≤ n) : Solution where
  x := (n : ℤ)
  y := 1
  k := 1 - (n : ℤ) ^ 3
  hx := by omega
  hy := le_rfl
  hk := by
    have hn2 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hn3 : (2 : ℤ) ^ 3 ≤ (n : ℤ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
    omega
  eq := by ring

@[simp]
theorem sol_neg_cube_add_one_x (n : ℕ) (hn : 2 ≤ n) :
    (sol_neg_cube_add_one n hn).x = (n : ℤ) := rfl

@[simp]
theorem sol_neg_cube_add_one_y (n : ℕ) (hn : 2 ≤ n) :
    (sol_neg_cube_add_one n hn).y = 1 := rfl

@[simp]
theorem sol_neg_cube_add_one_k (n : ℕ) (hn : 2 ≤ n) :
    (sol_neg_cube_add_one n hn).k = 1 - (n : ℤ) ^ 3 := rfl

/-- Real cast of `|(sol_neg_cube_add_one n hn).k|`: `n^3 - 1`. -/
theorem sol_neg_cube_add_one_abs_k_real (n : ℕ) (hn : 2 ≤ n) :
    ((|(sol_neg_cube_add_one n hn).k| : ℤ) : ℝ) = (n : ℝ) ^ 3 - 1 := by
  simp only [sol_neg_cube_add_one_k]
  have h1 : (1 : ℤ) ≤ (n : ℤ) ^ 3 := by
    have hn2 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have h23 : (2 : ℤ) ^ 3 ≤ (n : ℤ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
    linarith
  rw [abs_of_nonpos (by linarith)]
  push_cast
  ring

/-- Every solution `(n, 1, 1 - n^3)` with `n ≥ 2` is primitive. -/
theorem sol_neg_cube_add_one_isPrimitive (n : ℕ) (hn : 2 ≤ n) :
    (sol_neg_cube_add_one n hn).IsPrimitive := by
  rw [Solution.isPrimitive_iff]
  simp

/-- Invariant `M = n^3` for `(n, 1, 1 - n^3)` (`n ≥ 2`). -/
theorem sol_neg_cube_add_one_M (n : ℕ) (hn : 2 ≤ n) :
    (sol_neg_cube_add_one n hn).M = n ^ 3 := by
  rw [Solution.M_def]
  simp only [sol_neg_cube_add_one_x, sol_neg_cube_add_one_y, Int.natAbs_natCast,
    Int.natAbs_one, one_pow]
  have hn3 : 1 ≤ n ^ 3 := by
    have : 8 ≤ n ^ 3 := by
      have : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
      omega
    omega
  exact max_eq_left hn3

/-- Invariant `P = n * (n^3 - 1)` for `(n, 1, 1 - n^3)` (`n ≥ 2`). -/
theorem sol_neg_cube_add_one_P (n : ℕ) (hn : 2 ≤ n) :
    (sol_neg_cube_add_one n hn).P = n * (n ^ 3 - 1) := by
  rw [Solution.P_def]
  simp only [sol_neg_cube_add_one_x, sol_neg_cube_add_one_y, sol_neg_cube_add_one_k,
    Int.natAbs_natCast, Int.natAbs_one, mul_one]
  have hn3 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
  have hk_abs : (1 - (n : ℤ) ^ 3).natAbs = n ^ 3 - 1 := by
    zify [hn3]
    have hle : 1 - (n : ℤ) ^ 3 ≤ 0 := by
      have : (1 : ℤ) ≤ (n : ℤ) ^ 3 := by exact_mod_cast hn3
      linarith
    rw [abs_of_nonpos hle]
    ring
  rw [hk_abs]

/-- Every member of `(n, 1, 1 - n^3)` (`n ≥ 2`) satisfies $G_a > 3/4$. -/
theorem three_quarters_lt_approxGain_sol_neg_cube_add_one (n : ℕ) (hn : 2 ≤ n) :
    (3 : ℝ) / 4 < (sol_neg_cube_add_one n hn).approxGain := by
  have hM_eq : ((sol_neg_cube_add_one n hn).M : ℝ) = (n : ℝ) ^ 3 := by
    exact_mod_cast sol_neg_cube_add_one_M n hn
  have hP_eq : ((sol_neg_cube_add_one n hn).P : ℝ) = (n : ℝ) * ((n : ℝ) ^ 3 - 1) := by
    have h := sol_neg_cube_add_one_P n hn
    have hn3 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
    have hr := congrArg (fun m : ℕ ↦ (m : ℝ)) h
    push_cast [hn3] at hr
    exact hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hP_lt : ((sol_neg_cube_add_one n hn).P : ℝ) < (n : ℝ) ^ 4 := by
    rw [hP_eq]
    have : (n : ℝ) * ((n : ℝ) ^ 3 - 1) = (n : ℝ) ^ 4 - (n : ℝ) := by ring
    linarith
  have hP_pos : (0 : ℝ) < ((sol_neg_cube_add_one n hn).P : ℝ) := by
    exact_mod_cast (by have := (sol_neg_cube_add_one n hn).two_le_P; omega :
      0 < (sol_neg_cube_add_one n hn).P)
  have hlogP_lt : Real.log ((sol_neg_cube_add_one n hn).P : ℝ) < 4 * Real.log (n : ℝ) := by
    have h := Real.log_lt_log hP_pos hP_lt
    rwa [Real.log_pow, show ((4 : ℕ) : ℝ) = 4 by norm_num] at h
  have hlogM_eq : Real.log ((sol_neg_cube_add_one n hn).M : ℝ) = 3 * Real.log (n : ℝ) := by
    rw [hM_eq, Real.log_pow]
    norm_num
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Solution.approxGain_def, hlogM_eq,
    lt_div_iff₀ (sol_neg_cube_add_one n hn).log_P_pos]
  linarith

/-- Limit $G_a \to 3/4$ along the shifted natural sequence $(n + 2, 1, 1 - (n + 2)^3)$. -/
theorem tendsto_approxGain_sol_neg_cube_add_one_nat :
    Filter.Tendsto (fun n : ℕ ↦ (sol_neg_cube_add_one (n + 2) (by omega)).approxGain)
      Filter.atTop (nhds (3 / 4)) := by
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log ((n + 2 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨Nat.ceil B, fun n hn ↦ ?_⟩
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil B ≤ n + 2)
    exact h1.trans h2
  have hupper_tend :
      Filter.Tendsto (fun n : ℕ ↦
          3 * Real.log ((n + 2 : ℕ) : ℝ) / (4 * Real.log ((n + 2 : ℕ) : ℝ) - Real.log 2))
        Filter.atTop (nhds (3 / 4)) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ Real.log 2 / Real.log ((n + 2 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hlog_top
    have hfrac : Filter.Tendsto
        (fun n : ℕ ↦ (3 : ℝ) / (4 - Real.log 2 / Real.log ((n + 2 : ℕ) : ℝ)))
        Filter.atTop (nhds (3 / (4 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hinv) (by norm_num)
    rw [sub_zero] at hfrac
    refine hfrac.congr' ?_
    filter_upwards [hlog_top.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
  · filter_upwards with n
    exact (three_quarters_lt_approxGain_sol_neg_cube_add_one (n + 2) (by omega)).le
  · filter_upwards with n
    set m : ℕ := n + 2
    have hm2 : 2 ≤ m := by omega
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
    have hM_eq : ((sol_neg_cube_add_one m hm2).M : ℝ) = (m : ℝ) ^ 3 := by
      exact_mod_cast sol_neg_cube_add_one_M m hm2
    have hP_eq : ((sol_neg_cube_add_one m hm2).P : ℝ) = (m : ℝ) * ((m : ℝ) ^ 3 - 1) := by
      have h := sol_neg_cube_add_one_P m hm2
      have hm3 : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m (by omega)
      have hr := congrArg (fun k : ℕ ↦ (k : ℝ)) h
      push_cast [hm3] at hr
      exact hr
    have hm3_ge8 : (8 : ℝ) ≤ (m : ℝ) ^ 3 := by
      have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have h23 : (2 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h2m 3
      linarith
    have hP_ge : (m : ℝ) ^ 4 / 2 ≤ ((sol_neg_cube_add_one m hm2).P : ℝ) := by
      rw [hP_eq]
      have : (m : ℝ) ^ 4 / 2 ≤ (m : ℝ) ^ 4 - (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
        nlinarith
      linarith
    have hlogP_ge : 4 * Real.log (m : ℝ) - Real.log 2 ≤
        Real.log ((sol_neg_cube_add_one m hm2).P : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have h := Real.log_le_log (by positivity) hP_ge
      rw [Real.log_div (pow_pos hm_pos 4).ne' (by norm_num), Real.log_pow] at h
      push_cast at h
      exact h
    have hden_pos : 0 < 4 * Real.log (m : ℝ) - Real.log 2 := by
      rcases eq_or_lt_of_le (by exact_mod_cast hm2 : (2 : ℝ) ≤ m) with hm_eq | hm_gt
      · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [← hm_eq]
        linarith
      · have : Real.log 2 < Real.log (m : ℝ) := Real.log_lt_log (by norm_num) hm_gt
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        linarith
    have hlogM_eq : Real.log ((sol_neg_cube_add_one m hm2).M : ℝ) = 3 * Real.log (m : ℝ) := by
      rw [hM_eq, Real.log_pow]
      norm_num
    rw [Solution.approxGain_def, hlogM_eq]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hlogP_ge

/-- Limit $G_a \to 3/4$ along the family $(n, 1, 1 - n^3)$ ($n \ge 2$). -/
theorem tendsto_approxGain_sol_neg_cube_add_one :
    Filter.Tendsto (fun n : {n : ℕ // 2 ≤ n} ↦ (sol_neg_cube_add_one n.1 n.2).approxGain)
      Filter.atTop (nhds (3 / 4)) := by
  have hcomp : Filter.Tendsto
      (fun n : {n : ℕ // 2 ≤ n} ↦ (sol_neg_cube_add_one ((n.1 - 2) + 2) (by omega)).approxGain)
      Filter.atTop (nhds (3 / 4)) := by
    refine tendsto_approxGain_sol_neg_cube_add_one_nat.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨⟨b + 2, by omega⟩, fun a ha ↦ ?_⟩
    have ha' : b + 2 ≤ a.1 := ha
    omega
  refine hcomp.congr' ?_
  filter_upwards with n
  have hne : (n.1 - 2) + 2 = n.1 := Nat.sub_add_cancel n.2
  congr 1
  ext <;> simp [hne]

/-- Optimality of the lower bound $3/4$ in `prop_kappa_b`: for every $\kappa \in [6/11, 3/4)$, the
family $\mathcal S = \{(n, 1, 1 - n^3) : n \ge 2\}$ satisfies the Hall-exponent hypothesis of
`prop_kappa_b` for every $\delta \in (0, \gamma(\kappa))$, yet its conclusion fails for
$\varepsilon = (3/4 - \kappa)/2 > 0$. -/
theorem three_quarters_optimal {κ : ℝ} (hκ_lo : 6 / 11 ≤ κ) (hκ_hi : κ < 3 / 4) :
    let S : Set Solution :=
      Set.range (fun n : {n : ℕ // 2 ≤ n} ↦ sol_neg_cube_add_one n.1 n.2)
    (∀ δ ∈ Set.Ioo (0 : ℝ) (gamma κ),
      {s ∈ S | ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ (gamma κ - δ)}.Finite) ∧
    ∃ ε : ℝ, 0 < ε ∧ {s ∈ S | κ + ε < s.approxGain}.Infinite := by
  intro S
  refine ⟨?_, (3 / 4 - κ) / 2, by linarith, ?_⟩
  · intro δ hδ
    have hκ_mem : κ ∈ Set.Ico (6 / 11) (6 / 5) := ⟨hκ_lo, by linarith⟩
    have hγ_le : gamma κ ≤ 3 := gamma_le_three_of_mem_Ico hκ_mem
    set e : ℝ := gamma κ - δ
    have he_lt : e < 3 := by linarith [hδ.1]
    have h3e_pos : 0 < 3 - e := sub_pos.mpr he_lt
    set N : ℕ := Nat.floor (Real.exp (Real.log 2 / (3 - e))) + 1
    have hfin_pre : {n : {n : ℕ // 2 ≤ n} |
        ((|(sol_neg_cube_add_one n.1 n.2).k| : ℤ) : ℝ) <
          ((sol_neg_cube_add_one n.1 n.2).x : ℝ) ^ e}.Finite := by
      have hsub : {n : {n : ℕ // 2 ≤ n} |
          ((|(sol_neg_cube_add_one n.1 n.2).k| : ℤ) : ℝ) <
            ((sol_neg_cube_add_one n.1 n.2).x : ℝ) ^ e} ⊆
          (Subtype.val ⁻¹' Set.Iic N) := by
        intro n hn
        change n.1 ≤ N
        change ((|(sol_neg_cube_add_one n.1 n.2).k| : ℤ) : ℝ) <
          ((sol_neg_cube_add_one n.1 n.2).x : ℝ) ^ e at hn
        have hk_eq := sol_neg_cube_add_one_abs_k_real n.1 n.2
        have hx_eq : ((sol_neg_cube_add_one n.1 n.2).x : ℝ) = (n.1 : ℝ) := by simp
        rw [hk_eq, hx_eq] at hn
        have hn2 : (2 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast n.2
        have hn_pos : (0 : ℝ) < (n.1 : ℝ) := by linarith
        have hn3_ge8 : (8 : ℝ) ≤ (n.1 : ℝ) ^ 3 := by
          have h23 : (2 : ℝ) ^ 3 ≤ (n.1 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
          linarith
        have hhalf : (n.1 : ℝ) ^ 3 / 2 < (n.1 : ℝ) ^ e := by linarith
        have hlog : Real.log ((n.1 : ℝ) ^ 3 / 2) < Real.log ((n.1 : ℝ) ^ e) :=
          Real.log_lt_log (by positivity) hhalf
        rw [Real.log_div (pow_pos hn_pos 3).ne' (by norm_num), Real.log_pow,
          Real.log_rpow hn_pos] at hlog
        push_cast at hlog
        have hlogn : Real.log (n.1 : ℝ) < Real.log 2 / (3 - e) := by
          rw [lt_div_iff₀ h3e_pos]
          linarith
        have hn_exp : (n.1 : ℝ) < Real.exp (Real.log 2 / (3 - e)) := by
          rw [← Real.log_lt_log_iff hn_pos (Real.exp_pos _), Real.log_exp]
          exact hlogn
        exact Nat.le_of_lt (by exact_mod_cast hn_exp.trans (Nat.lt_floor_add_one _))
      exact ((Set.finite_Iic N).preimage Subtype.val_injective.injOn).subset hsub
    refine (hfin_pre.image (fun n : {n : ℕ // 2 ≤ n} ↦ sol_neg_cube_add_one n.1 n.2)).subset ?_
    rintro s ⟨⟨n, rfl⟩, hlt⟩
    exact ⟨n, hlt, rfl⟩
  · let g : ℕ → Solution := fun m ↦ sol_neg_cube_add_one (m + 2) (by omega)
    have hg_inj : Function.Injective g := by
      intro a b hab
      have hx : (g a).x = (g b).x := congrArg Solution.x hab
      simp only [g, sol_neg_cube_add_one_x] at hx
      omega
    refine (Set.infinite_univ.image hg_inj.injOn).mono ?_
    rintro s ⟨m, -, rfl⟩
    refine ⟨⟨⟨m + 2, by omega⟩, rfl⟩, ?_⟩
    have hgt := three_quarters_lt_approxGain_sol_neg_cube_add_one (m + 2) (by omega)
    linarith

/-! ### Critical correspondence between limiting Hall exponent and approximation gain -/

/-- Along a sequence of solutions $s_n$ with $x_n \to \infty$ and Hall exponent
$\log |k_n| / \log x_n \to c < 3$, the approximation gain converges to $3 / (5/2 + c)$. -/
theorem tendsto_approxGain_of_tendsto_hallExponent {s : ℕ → Solution} {c : ℝ} (hc : c < 3)
    (hx_top : Filter.Tendsto (fun n ↦ (s n).x) Filter.atTop Filter.atTop)
    (hc_tend : Filter.Tendsto (fun n ↦ if h : 2 ≤ (s n).x then (s n).hallExponent h else 0)
      Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n ↦ (s n).approxGain) Filter.atTop (nhds (3 / (5 / 2 + c))) := by
  have hx_real_top : Filter.Tendsto (fun n ↦ ((s n).x : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_intCast_atTop_atTop.comp hx_top
  have hlogx_top : Filter.Tendsto (fun n ↦ Real.log ((s n).x : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hx_real_top
  have hx2_ev : ∀ᶠ n in Filter.atTop, 2 ≤ (s n).x := hx_top.eventually_ge_atTop 2
  have hc_nonneg : 0 ≤ c := by
    refine ge_of_tendsto hc_tend ?_
    filter_upwards [hx2_ev] with n hn
    split_ifs
    exact (s n).hallExponent_nonneg hn
  set η : ℝ := (3 - c) / 2
  have hη_pos : 0 < η := by
    dsimp only [η]
    linarith
  have hk_ev : ∀ᶠ n in Filter.atTop, ((|(s n).k| : ℤ) : ℝ) ≤ ((s n).x : ℝ) ^ 3 / 2 := by
    have hce : ∀ᶠ n in Filter.atTop,
        (if h : 2 ≤ (s n).x then (s n).hallExponent h else 0) ≤ c + η :=
      hc_tend.eventually (ge_mem_nhds (by dsimp only [η]; linarith : c < c + η))
    filter_upwards [hx2_ev, hce, hlogx_top.eventually_ge_atTop (Real.log 2 / η),
      hlogx_top.eventually_gt_atTop 0] with n hn hc_le hlog_ge hlog_pos
    split_ifs at hc_le
    rw [Solution.hallExponent_def] at hc_le
    have hη_log : Real.log 2 ≤ η * Real.log ((s n).x : ℝ) := by
      have h := (div_le_iff₀ hη_pos).1 hlog_ge
      linarith
    have hlogk_le : Real.log ((|(s n).k| : ℤ) : ℝ) ≤
        3 * Real.log ((s n).x : ℝ) - Real.log 2 := by
      have h1 : Real.log ((|(s n).k| : ℤ) : ℝ) ≤ (c + η) * Real.log ((s n).x : ℝ) :=
        (div_le_iff₀ hlog_pos).1 hc_le
      have h2 : c + η = 3 - η := by
        simp only [η]
        ring
      rw [h2] at h1
      linarith
    have hx_pos : (0 : ℝ) < ((s n).x : ℝ) := by exact_mod_cast (s n).x_pos
    have hk_pos : (0 : ℝ) < ((|(s n).k| : ℤ) : ℝ) := by exact_mod_cast (s n).abs_k_pos
    have hlog_div : Real.log (((s n).x : ℝ) ^ 3 / 2) =
        3 * Real.log ((s n).x : ℝ) - Real.log 2 := by
      rw [Real.log_div (pow_pos hx_pos 3).ne' (by norm_num), Real.log_pow]
      norm_num
    rw [← hlog_div] at hlogk_le
    exact (Real.log_le_log_iff hk_pos (by positivity)).1 hlogk_le
  have hM_tend : Filter.Tendsto (fun n ↦ Real.log ((s n).M : ℝ) / Real.log ((s n).x : ℝ))
      Filter.atTop (nhds 3) := by
    have hupper : Filter.Tendsto
        (fun n ↦ 3 + Real.log (3 / 2) / Real.log ((s n).x : ℝ)) Filter.atTop (nhds 3) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlogx_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hlogx_top.eventually_gt_atTop 0] with n hlog_pos
      have hx_pos : (0 : ℝ) < ((s n).x : ℝ) := by exact_mod_cast (s n).x_pos
      have hx3_le : ((s n).x : ℝ) ^ 3 ≤ ((s n).M : ℝ) := by
        exact_mod_cast (s n).x_pow_three_le_M
      have h := Real.log_le_log (pow_pos hx_pos 3) hx3_le
      rw [Real.log_pow] at h
      push_cast at h
      exact (le_div_iff₀ hlog_pos).2 (by linarith)
    · filter_upwards [hk_ev, hlogx_top.eventually_gt_atTop 0] with n hk_le hlog_pos
      have hx_pos : (0 : ℝ) < ((s n).x : ℝ) := by exact_mod_cast (s n).x_pos
      have hM_pos : (0 : ℝ) < ((s n).M : ℝ) := by
        exact_mod_cast (by have := (s n).two_le_M; omega : 0 < (s n).M)
      have hy_sq_le : ((s n).y : ℝ) ^ 2 ≤ (3 / 2) * ((s n).x : ℝ) ^ 3 := by
        have heq : ((s n).y : ℝ) ^ 2 = ((s n).x : ℝ) ^ 3 + ((s n).k : ℝ) := by
          exact_mod_cast (s n).eq
        have hk_abs : ((s n).k : ℝ) ≤ ((|(s n).k| : ℤ) : ℝ) := by
          exact_mod_cast le_abs_self (s n).k
        linarith
      have hM_le : ((s n).M : ℝ) ≤ (3 / 2) * ((s n).x : ℝ) ^ 3 := by
        have hM_eq : ((s n).M : ℝ) = max (((s n).x : ℝ) ^ 3) (((s n).y : ℝ) ^ 2) := by
          exact_mod_cast (s n).M_coe_int
        rw [hM_eq]
        exact max_le (by linarith [pow_pos hx_pos 3]) hy_sq_le
      have h := Real.log_le_log hM_pos hM_le
      rw [Real.log_mul (by norm_num) (pow_pos hx_pos 3).ne', Real.log_pow] at h
      push_cast at h
      calc Real.log ((s n).M : ℝ) / Real.log ((s n).x : ℝ)
          ≤ (Real.log (3 / 2) + 3 * Real.log ((s n).x : ℝ)) / Real.log ((s n).x : ℝ) :=
            div_le_div_of_nonneg_right h hlog_pos.le
        _ = 3 + Real.log (3 / 2) / Real.log ((s n).x : ℝ) := by
            field_simp [hlog_pos.ne']
            ring
  have hy_tend : Filter.Tendsto (fun n ↦ Real.log ((s n).y : ℝ) / Real.log ((s n).x : ℝ))
      Filter.atTop (nhds (3 / 2)) := by
    have hlower : Filter.Tendsto
        (fun n ↦ 3 / 2 + Real.log (1 / 2) / (2 * Real.log ((s n).x : ℝ)))
        Filter.atTop (nhds (3 / 2)) := by
      have h2log : Filter.Tendsto (fun n ↦ 2 * Real.log ((s n).x : ℝ))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) hlogx_top
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h2log)
    have hupper : Filter.Tendsto
        (fun n ↦ 3 / 2 + Real.log (3 / 2) / (2 * Real.log ((s n).x : ℝ)))
        Filter.atTop (nhds (3 / 2)) := by
      have h2log : Filter.Tendsto (fun n ↦ 2 * Real.log ((s n).x : ℝ))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) hlogx_top
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h2log)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [hk_ev, hlogx_top.eventually_gt_atTop 0] with n hk_le hlog_pos
      have hx_pos : (0 : ℝ) < ((s n).x : ℝ) := by exact_mod_cast (s n).x_pos
      have hy_sq_ge : (1 / 2 : ℝ) * ((s n).x : ℝ) ^ 3 ≤ ((s n).y : ℝ) ^ 2 := by
        have heq : ((s n).y : ℝ) ^ 2 = ((s n).x : ℝ) ^ 3 + ((s n).k : ℝ) := by
          exact_mod_cast (s n).eq
        have hk_abs : -((|(s n).k| : ℤ) : ℝ) ≤ ((s n).k : ℝ) := by
          exact_mod_cast neg_abs_le (s n).k
        linarith
      have h := Real.log_le_log (by positivity) hy_sq_ge
      rw [Real.log_mul (by norm_num) (pow_pos hx_pos 3).ne', Real.log_pow, Real.log_pow] at h
      push_cast at h
      calc 3 / 2 + Real.log (1 / 2) / (2 * Real.log ((s n).x : ℝ))
          = (3 * Real.log ((s n).x : ℝ) + Real.log (1 / 2)) / (2 * Real.log ((s n).x : ℝ)) := by
              field_simp [hlog_pos.ne']
        _ ≤ (2 * Real.log ((s n).y : ℝ)) / (2 * Real.log ((s n).x : ℝ)) :=
              div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ = Real.log ((s n).y : ℝ) / Real.log ((s n).x : ℝ) := by
              field_simp [hlog_pos.ne']
    · filter_upwards [hk_ev, hlogx_top.eventually_gt_atTop 0] with n hk_le hlog_pos
      have hx_pos : (0 : ℝ) < ((s n).x : ℝ) := by exact_mod_cast (s n).x_pos
      have hy_pos : (0 : ℝ) < ((s n).y : ℝ) := by exact_mod_cast (s n).y_pos
      have hy_sq_le : ((s n).y : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * ((s n).x : ℝ) ^ 3 := by
        have heq : ((s n).y : ℝ) ^ 2 = ((s n).x : ℝ) ^ 3 + ((s n).k : ℝ) := by
          exact_mod_cast (s n).eq
        have hk_abs : ((s n).k : ℝ) ≤ ((|(s n).k| : ℤ) : ℝ) := by
          exact_mod_cast le_abs_self (s n).k
        linarith
      have h := Real.log_le_log (pow_pos hy_pos 2) hy_sq_le
      rw [Real.log_mul (by norm_num) (pow_pos hx_pos 3).ne', Real.log_pow, Real.log_pow] at h
      push_cast at h
      calc Real.log ((s n).y : ℝ) / Real.log ((s n).x : ℝ)
          = (2 * Real.log ((s n).y : ℝ)) / (2 * Real.log ((s n).x : ℝ)) := by
              field_simp [hlog_pos.ne']
        _ ≤ (3 * Real.log ((s n).x : ℝ) + Real.log (3 / 2)) / (2 * Real.log ((s n).x : ℝ)) :=
              div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ = 3 / 2 + Real.log (3 / 2) / (2 * Real.log ((s n).x : ℝ)) := by
              field_simp [hlog_pos.ne']
  have hP_tend : Filter.Tendsto (fun n ↦ Real.log ((s n).P : ℝ) / Real.log ((s n).x : ℝ))
      Filter.atTop (nhds (5 / 2 + c)) := by
    have hsum : Filter.Tendsto
        (fun n ↦ 1 + Real.log ((s n).y : ℝ) / Real.log ((s n).x : ℝ) +
          (if h : 2 ≤ (s n).x then (s n).hallExponent h else 0))
        Filter.atTop (nhds (1 + 3 / 2 + c)) :=
      (tendsto_const_nhds.add hy_tend).add hc_tend
    rw [show (1 : ℝ) + 3 / 2 + c = 5 / 2 + c by ring] at hsum
    refine hsum.congr' ?_
    filter_upwards [hx2_ev, hlogx_top.eventually_gt_atTop 0] with n hn hlog_pos
    split_ifs
    rw [Solution.hallExponent_def]
    have hx_pos : (0 : ℝ) < ((s n).x : ℝ) := by exact_mod_cast (s n).x_pos
    have hy_pos : (0 : ℝ) < ((s n).y : ℝ) := by exact_mod_cast (s n).y_pos
    have hk_pos : (0 : ℝ) < ((|(s n).k| : ℤ) : ℝ) := by exact_mod_cast (s n).abs_k_pos
    have hP_eq : ((s n).P : ℝ) = ((s n).x : ℝ) * ((s n).y : ℝ) * ((|(s n).k| : ℤ) : ℝ) := by
      exact_mod_cast (s n).P_coe_int
    rw [hP_eq, Real.log_mul (mul_pos hx_pos hy_pos).ne' hk_pos.ne',
      Real.log_mul hx_pos.ne' hy_pos.ne']
    field_simp [hlog_pos.ne']
  have hdiv : Filter.Tendsto
      (fun n ↦ (Real.log ((s n).M : ℝ) / Real.log ((s n).x : ℝ)) /
        (Real.log ((s n).P : ℝ) / Real.log ((s n).x : ℝ)))
      Filter.atTop (nhds (3 / (5 / 2 + c))) :=
    hM_tend.div hP_tend (by linarith)
  refine hdiv.congr' ?_
  filter_upwards [hlogx_top.eventually_gt_atTop 0] with n hlog_pos
  rw [Solution.approxGain_def]
  field_simp [hlog_pos.ne']

/-- Convenience form of `tendsto_approxGain_of_tendsto_hallExponent` when $2 \le (s_n).x$ holds
for all $n$. -/
theorem tendsto_approxGain_of_tendsto_hallExponent_of_forall {s : ℕ → Solution} {c : ℝ}
    (hc : c < 3) (hx : ∀ n, 2 ≤ (s n).x)
    (hx_top : Filter.Tendsto (fun n ↦ (s n).x) Filter.atTop Filter.atTop)
    (hc_tend : Filter.Tendsto (fun n ↦ (s n).hallExponent (hx n)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n ↦ (s n).approxGain) Filter.atTop (nhds (3 / (5 / 2 + c))) := by
  refine tendsto_approxGain_of_tendsto_hallExponent hc hx_top ?_
  refine hc_tend.congr' ?_
  filter_upwards with n
  simp [hx n]

/-- Under the critical hypothesis $c < 3$, the limiting approximation gain $L$ lies in
$(6/11, 6/5]$ and recovers the limiting Hall exponent via $c = \gamma(L)$. -/
theorem hallExponent_lim_eq_gamma_of_tendsto {s : ℕ → Solution} {c L : ℝ} (hc : c < 3)
    (hx_top : Filter.Tendsto (fun n ↦ (s n).x) Filter.atTop Filter.atTop)
    (hc_tend : Filter.Tendsto (fun n ↦ if h : 2 ≤ (s n).x then (s n).hallExponent h else 0)
      Filter.atTop (nhds c))
    (hL : Filter.Tendsto (fun n ↦ (s n).approxGain) Filter.atTop (nhds L)) :
    L = 3 / (5 / 2 + c) ∧ L ∈ Set.Ioc (6 / 11) (6 / 5) ∧ c = gamma L := by
  have hlim := tendsto_approxGain_of_tendsto_hallExponent hc hx_top hc_tend
  have hEq : L = 3 / (5 / 2 + c) := tendsto_nhds_unique hL hlim
  have hx2_ev : ∀ᶠ n in Filter.atTop, 2 ≤ (s n).x := hx_top.eventually_ge_atTop 2
  have hc_nonneg : 0 ≤ c := by
    refine ge_of_tendsto hc_tend ?_
    filter_upwards [hx2_ev] with n hn
    split_ifs
    exact (s n).hallExponent_nonneg hn
  have hmem : L ∈ Set.Ioc (6 / 11) (6 / 5) := hEq ▸ critical_mapsTo ⟨hc_nonneg, hc⟩
  have hγ : c = gamma L := by
    rw [hEq, gamma_three_div]
  exact ⟨hEq, hmem, hγ⟩

private lemma sol_two_three_one_coords :
    Solution.sol_two_three_one.x = 2 ∧
      Solution.sol_two_three_one.y = 3 ∧ Solution.sol_two_three_one.k = 1 := by
  let s := Solution.sol_two_three_one
  obtain ⟨-, hM, hP, -⟩ := Solution.sol_two_three_one_spec
  have hx3 : s.x ^ 3 ≤ 9 := by
    have h := s.x_pow_three_le_M
    rw [hM] at h
    exact_mod_cast h
  have hy2 : s.y ^ 2 ≤ 9 := by
    have h := s.y_sq_le_M
    rw [hM] at h
    exact_mod_cast h
  have hx_le2 : s.x ≤ 2 := by
    by_contra hgt
    have : (3 : ℤ) ^ 3 ≤ s.x ^ 3 := pow_le_pow_left₀ (by norm_num) (by omega) 3
    linarith
  have hy_le3 : s.y ≤ 3 := by
    by_contra hgt
    have : (4 : ℤ) ^ 2 ≤ s.y ^ 2 := pow_le_pow_left₀ (by norm_num) (by omega) 2
    linarith
  have hM_eq : max (s.x ^ 3) (s.y ^ 2) = 9 := by
    have h := s.M_coe_int
    rw [hM] at h
    exact_mod_cast h.symm
  have hx_cases : s.x = 1 ∨ s.x = 2 := by
    have := s.hx
    omega
  have hy2_eq : s.y ^ 2 = 9 := by
    rcases le_total (s.x ^ 3) (s.y ^ 2) with h | h
    · rwa [max_eq_right h] at hM_eq
    · rw [max_eq_left h] at hM_eq
      rcases hx_cases with hx1 | hx2
      · rw [hx1] at hM_eq
        norm_num at hM_eq
      · rw [hx2] at hM_eq
        norm_num at hM_eq
  have hy_eq : s.y = 3 := by
    have hy1 := s.hy
    rcases (by omega : s.y = 1 ∨ s.y = 2 ∨ s.y = 3) with h1 | h2 | h3 <;> nlinarith
  have hP_eq : s.x * s.y * |s.k| = 6 := by
    have h := s.P_coe_int
    rw [hP] at h
    exact_mod_cast h.symm
  rw [hy_eq] at hP_eq
  have hk_eq : s.k = 9 - s.x ^ 3 := by
    have heq := s.eq
    rw [hy_eq] at heq
    linarith
  rcases hx_cases with hx1 | hx2
  · exfalso
    rw [hx1] at hP_eq hk_eq
    norm_num at hk_eq
    rw [hk_eq] at hP_eq
    norm_num at hP_eq
  · exact ⟨hx2, hy_eq, by rw [hx2] at hk_eq; linarith⟩

/-- Coordinate bound $2 \le (2, 3, 1).x$ for `Solution.sol_two_three_one`. -/
theorem two_le_sol_two_three_one_x : 2 ≤ Solution.sol_two_three_one.x := by
  have hx := sol_two_three_one_coords.1
  omega

/-- Non-example witness 1: the solution $(2, 3, 1)$ has Hall exponent $0$. -/
theorem sol_two_three_one_hallExponent :
    Solution.sol_two_three_one.hallExponent two_le_sol_two_three_one_x = 0 := by
  rw [Solution.hallExponent_def]
  have hk1 : Solution.sol_two_three_one.k = 1 := sol_two_three_one_coords.2.2
  rw [hk1]
  simp

/-- Non-example witness 1: the solution $(2, 3, 1)$ has approximation gain $\log 9 / \log 6$. -/
theorem sol_two_three_one_approxGain :
    Solution.sol_two_three_one.approxGain = Real.log 9 / Real.log 6 := by
  rw [Solution.approxGain_def]
  obtain ⟨-, hM, hP, -⟩ := Solution.sol_two_three_one_spec
  rw [hM, hP]
  norm_num

/-- Non-example witness 1: $(2, 3, 1)$ satisfies $G_a > 6/5$. -/
theorem six_div_five_lt_sol_two_three_one_approxGain :
    (6 : ℝ) / 5 < Solution.sol_two_three_one.approxGain := by
  rw [sol_two_three_one_approxGain]
  have hpow : (6 : ℝ) ^ 6 < (9 : ℝ) ^ 5 := by norm_num
  have hlog : Real.log ((6 : ℝ) ^ 6) < Real.log ((9 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog6]
  linarith

/-- Non-example witness 1: the limiting formula $G_a = 3 / (5/2 + c)$ fails for the individual
solution $(2, 3, 1)$, whose Hall exponent is $0$ while $G_a > 6/5 = 3/(5/2 + 0)$. -/
theorem sol_two_three_one_approxGain_ne :
    Solution.sol_two_three_one.approxGain ≠
      3 / (5 / 2 + Solution.sol_two_three_one.hallExponent two_le_sol_two_three_one_x) := by
  rw [sol_two_three_one_hallExponent]
  have hgt := six_div_five_lt_sol_two_three_one_approxGain
  norm_num
  linarith

/-- Non-example witness 2: along the family $(n, 1, 1 - n^3)$ ($n \ge 2$), the Hall exponent
converges to $3$ (outside $c < 3$), even though $G_a \to 3/4 \in (6/11, 6/5]$. -/
theorem tendsto_hallExponent_sol_neg_cube_add_one :
    Filter.Tendsto
      (fun n : {n : ℕ // 2 ≤ n} ↦
        (sol_neg_cube_add_one n.1 n.2).hallExponent
          (by rw [sol_neg_cube_add_one_x]; exact_mod_cast n.2))
      Filter.atTop (nhds 3) := by
  have hlog_top : Filter.Tendsto (fun n : {n : ℕ // 2 ≤ n} ↦ Real.log (n.1 : ℝ))
      Filter.atTop Filter.atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    refine Filter.tendsto_atTop_atTop.2 fun B ↦ ?_
    refine ⟨⟨Nat.ceil B + 2, by omega⟩, fun a ha ↦ ?_⟩
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) ≤ (a.1 : ℝ) := by
      exact_mod_cast (by have : Nat.ceil B + 2 ≤ a.1 := ha; omega)
    exact h1.trans h2
  have hlower : Filter.Tendsto
      (fun n : {n : ℕ // 2 ≤ n} ↦ 3 - Real.log 2 / Real.log (n.1 : ℝ))
      Filter.atTop (nhds 3) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards with n
    have hn2 : (2 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast n.2
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := by linarith
    have hlogn_pos : 0 < Real.log (n.1 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n.1))
    have hk_eq := sol_neg_cube_add_one_abs_k_real n.1 n.2
    have hn3_ge8 : (8 : ℝ) ≤ (n.1 : ℝ) ^ 3 := by
      have h23 : (2 : ℝ) ^ 3 ≤ (n.1 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
      linarith
    have hk_ge : (n.1 : ℝ) ^ 3 / 2 ≤ ((|(sol_neg_cube_add_one n.1 n.2).k| : ℤ) : ℝ) := by
      linarith
    have h := Real.log_le_log (by positivity) hk_ge
    rw [Real.log_div (pow_pos hn_pos 3).ne' (by norm_num), Real.log_pow,
      show ((3 : ℕ) : ℝ) = 3 by norm_num] at h
    rw [Solution.hallExponent_def, sol_neg_cube_add_one_x]
    calc 3 - Real.log 2 / Real.log (n.1 : ℝ)
        = (3 * Real.log (n.1 : ℝ) - Real.log 2) / Real.log (n.1 : ℝ) := by
            field_simp [hlogn_pos.ne']
      _ ≤ Real.log ((|(sol_neg_cube_add_one n.1 n.2).k| : ℤ) : ℝ) / Real.log (n.1 : ℝ) :=
            div_le_div_of_nonneg_right h hlogn_pos.le
  · filter_upwards with n
    have hlogn_pos : 0 < Real.log (n.1 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n.1))
    have hk_eq := sol_neg_cube_add_one_abs_k_real n.1 n.2
    have hk_pos : (0 : ℝ) < ((|(sol_neg_cube_add_one n.1 n.2).k| : ℤ) : ℝ) := by
      exact_mod_cast (sol_neg_cube_add_one n.1 n.2).abs_k_pos
    have hk_le : ((|(sol_neg_cube_add_one n.1 n.2).k| : ℤ) : ℝ) ≤ (n.1 : ℝ) ^ 3 := by linarith
    have h := Real.log_le_log hk_pos hk_le
    rw [Real.log_pow, show ((3 : ℕ) : ℝ) = 3 by norm_num] at h
    rw [Solution.hallExponent_def, sol_neg_cube_add_one_x]
    exact (div_le_iff₀ hlogn_pos).2 (by linarith)

/-- Non-example witness 2: for the limit $G_a \to 3/4$ of `(n, 1, 1 - n^3)`, the critical map
would predict $\gamma(3/4) = 3/2$, differing from the actual limiting Hall exponent $3$. -/
theorem gamma_three_quarters_ne_three : gamma (3 / 4) ≠ 3 := by
  rw [gamma_three_quarters]
  norm_num

end Papers.arxiv_2609_35252

end
