module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Escudero Gutiérrez, Miquel
   Saucedo, Carlos Palazuelos, "Optimal inequalities for completely bounded polynomials and the
   limitations of quantum query algorithms", arXiv:2609.05201 (v1),
   https://arxiv.org/abs/2609.05201. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05201.PolynomialMethod
public import PaperLib.Analysis.BooleanFunction.AaronsonAmbainis

/-!
# Classical Query Simulation from Influence Inequalities

Adaptive and non-adaptive classical simulation theorems for polynomials on the Boolean hypercube
under variance-influence, total-influence, and root-influence hypotheses, together with the
deduction of classical decision-tree simulation for standard quantum query algorithms from the
Aaronson–Ambainis conjecture, formalizing Section 1.1 (Conjectures 1.1–1.2), Theorem 1.4, and
Section 3.2 (Theorems 3.4–3.5 and Claim 3.6) of `arXiv:2609.05201v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_05201.StandardQQA.hasFourierDegreeLE_acceptProb`,
  `Papers.arxiv_2609_05201.StandardQQA.exists_dtree_of_aaronsonAmbainisConjecture`:
  Walsh–Fourier degree-$2t$ bound on `StandardQQA` acceptance probabilities and deduction of
  polynomial-depth decision-tree simulation from `BooleanFunction.AaronsonAmbainisConjecture`.
- `Papers.arxiv_2609_05201.exists_dtree_simAA`: Theorem 3.4, the Aaronson–Ambainis adaptive
  decision-tree simulation theorem parameterized by exact Fourier degree `fourierDeg p`.
- `Papers.arxiv_2609_05201.rec_le_of_step_ceil`,
  `Papers.arxiv_2609_05201.rec_le_of_step_floor`: Claim 3.6, reciprocal-telescoping decay
  bounds for sequences satisfying $a_{j+1} \le a_j (1 - a_j / K)$.
- `Papers.arxiv_2609_05201.simInfTree`, `Papers.arxiv_2609_05201.remTotalInf`,
  `Papers.arxiv_2609_05201.remCubeVar`, `Papers.arxiv_2609_05201.cubeExpect_remTotalInf_le`,
  `Papers.arxiv_2609_05201.one_sub_half_le_prob_remTotalInf_le`,
  `Papers.arxiv_2609_05201.one_sub_half_le_prob_remCubeVar_le`,
  `Papers.arxiv_2609_05201.exists_dtree_simInf`: Theorem 3.5, adaptive decision-tree
  simulation of depth $\le 4 w(\deg p) / (\delta^2 \varepsilon^2)$ under total-influence bounds
  $\mathrm{Inf}[q]^2 / w(\deg q) \le \max_i \mathrm{Inf}_i[q]$.
- `Papers.arxiv_2609_05201.exists_junta_l2_of_sqrt_coordInf`,
  `Papers.arxiv_2609_05201.exists_nonAdaptiveDet_of_sqrt_coordInf`: Theorem 1.4, $L^2$ junta
  approximation and deterministic non-adaptive classical query simulation from
  $(\sum_i \sqrt{\mathrm{Inf}_i[p]})^2 / (\varepsilon^2 \delta)$.

## Source correspondence

- `paper.tex` (`arXiv:2609.05201v1`):
  - Conjectures 1.1 and 1.2 (Simulation Conjecture and Aaronson–Ambainis Conjecture):
    `QuantumQuery.SimulationConjecture`, `BooleanFunction.AaronsonAmbainisConjecture`,
    `BooleanFunction.AaronsonAmbainisConjecture.imp_simulationConjecture`,
    `Papers.arxiv_2609_05201.StandardQQA.exists_dtree_of_aaronsonAmbainisConjecture`.
  - Theorem 3.4: `Papers.arxiv_2609_05201.exists_dtree_simAA`.
  - Claim 3.6: `Papers.arxiv_2609_05201.rec_le_of_step_ceil`,
    `Papers.arxiv_2609_05201.rec_le_of_step_floor`.
  - Theorem 3.5 (and its variance, total-influence, and expectation bounds):
    `Papers.arxiv_2609_05201.simInfTree`, `Papers.arxiv_2609_05201.remTotalInf`,
    `Papers.arxiv_2609_05201.remCubeVar`,
    `Papers.arxiv_2609_05201.cubeExpect_remTotalInf_le`,
    `Papers.arxiv_2609_05201.one_sub_half_le_prob_remTotalInf_le`,
    `Papers.arxiv_2609_05201.one_sub_half_le_prob_remCubeVar_le`,
    `Papers.arxiv_2609_05201.exists_dtree_simInf`.
  - Theorem 1.4:
    `Papers.arxiv_2609_05201.exists_junta_l2_of_sqrt_coordInf`,
    `Papers.arxiv_2609_05201.exists_nonAdaptiveDet_of_sqrt_coordInf`.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_05201

open scoped BigOperators

/-! ### Section 1: `StandardQQA` Degree Bound and Aaronson–Ambainis Simulation Bridge -/

section StandardQQASimulation

/-- The acceptance probability of a `StandardQQA` satisfies $|p(x)| \le 1$ on all inputs. -/
theorem StandardQQA.abs_acceptProb_le_one {n t : ℕ} (A : StandardQQA n t)
    (x : Fin n → Bool) : |A.acceptProb x| ≤ 1 := by
  rw [abs_of_nonneg (A.acceptProb_nonneg x)]; exact A.acceptProb_le_one x

/-- The acceptance probability of a $t$-query `StandardQQA` has Walsh–Fourier degree at most
$2t$. -/
theorem StandardQQA.hasFourierDegreeLE_acceptProb {n t : ℕ} (A : StandardQQA n t) :
    BooleanFunction.HasFourierDegreeLE (2 * t) A.acceptProb := by
  rcases A.exists_cb_multilinear with ⟨T, hT, _⟩
  have hexp : A.acceptProb = fun x : Fin n → Bool ↦ ∑ i : (Fin (2 * t) → Fin (2 * n)),
      multilinearCoeff T i * BooleanFunction.walshChar (oddQuerySet i) x :=
    funext fun x ↦ (hT x).trans ((multilinear_apply_eq_sum T _).trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [prod_oracleVec_eq_walshChar]))
  rw [BooleanFunction.hasFourierDegreeLE_iff]
  intro S hS; rw [hexp, BooleanFunction.fourierCoeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar]
  have hcard : (oddQuerySet i).card ≤ 2 * t := by simpa using card_oddQuerySet_le i
  have hne : oddQuerySet i ≠ S := fun heq ↦ by subst heq; omega
  simp [hne]

/-- Exact Walsh–Fourier degree bound $\mathrm{fourierDeg}(A.\mathrm{acceptProb}) \le 2t$ for a
$t$-query `StandardQQA`. -/
theorem StandardQQA.fourierDeg_acceptProb_le {n t : ℕ} (A : StandardQQA n t) :
    fourierDeg A.acceptProb ≤ 2 * t :=
  fourierDeg_le_iff.mpr A.hasFourierDegreeLE_acceptProb

/-- Assuming `BooleanFunction.AaronsonAmbainisConjecture`, every $t$-query `StandardQQA` ($t \ge 1$)
can be $\varepsilon$-approximated on at least a $1 - \delta$ fraction of inputs by a deterministic
decision tree of depth polynomial in $t$, $1/\varepsilon$, and $1/\delta$. -/
theorem StandardQQA.exists_dtree_of_aaronsonAmbainisConjecture
    (hAA : BooleanFunction.AaronsonAmbainisConjecture) :
    ∃ (C κ₁ κ₂ κ₃ : ℝ), 0 < C ∧ 0 < κ₁ ∧ 0 < κ₂ ∧ 0 < κ₃ ∧
      ∀ (n t : ℕ) (A : StandardQQA n t), 1 ≤ t →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
          ∃ T : QueryComplexity.DTree (Fin n) Bool ℝ,
            (T.depth : ℝ) ≤ C * (t : ℝ) ^ κ₁ / (ε ^ κ₂ * δ ^ κ₃) ∧
            1 - δ ≤ approxFraction T.eval A.acceptProb ε := by
  obtain ⟨c₀, α, β, hc₀, hα, hβ, hAA_bound⟩ :=
    BooleanFunction.aaronsonAmbainisConjecture_iff.mp hAA
  let P : ∀ n : ℕ, Set ((Fin n → Bool) → ℝ) := fun n ↦ {q | ∀ x, |q x| ≤ 1}
  have hclosed : BooleanFunction.IsRestrictionClosed P :=
    BooleanFunction.isRestrictionClosed_iff.mpr fun _ _ hq i b y ↦
      BooleanFunction.abs_restrictCoord_le hq y
  let w : ℕ → ℝ → ℝ := fun d v ↦ c₀ * v ^ α / ((max d 1 : ℕ) : ℝ) ^ β
  have hw_deg : ∀ ⦃d₁ d₂ : ℕ⦄ ⦃v : ℝ⦄, d₁ ≤ d₂ → 0 ≤ v → w d₂ v ≤ w d₁ v := fun d₁ d₂ v hd hv ↦ by
    dsimp [w]
    have hm1 : (0 : ℝ) < ((max d₁ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right d₁ 1
    have hm12 : ((max d₁ 1 : ℕ) : ℝ) ≤ ((max d₂ 1 : ℕ) : ℝ) := by
      exact_mod_cast max_le_max_right 1 hd
    exact div_le_div_of_nonneg_left (mul_nonneg hc₀.le (Real.rpow_nonneg hv α))
      (by positivity) (Real.rpow_le_rpow (by positivity) hm12 hβ.le)
  have hw_var : ∀ ⦃d : ℕ⦄ ⦃v₁ v₂ : ℝ⦄, 0 ≤ v₁ → v₁ ≤ v₂ → w d v₁ ≤ w d v₂ :=
    fun _ _ _ hv₁ hv₁₂ ↦ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv₁ hv₁₂ hα.le) hc₀.le) (by positivity)
  have hw_inf : ∀ ⦃n d : ℕ⦄ ⦃q : (Fin n → Bool) → ℝ⦄,
      q ∈ P n → BooleanFunction.HasFourierDegreeLE d q →
        w d (BooleanFunction.cubeVar q) ≤ BooleanFunction.maxCoordInf q := fun n d q hq hdeg ↦ by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hv0 : BooleanFunction.cubeVar q = 0 := by
        have htot := hdeg.totalInf_le_mul_cubeVar; simp at htot
        linarith [BooleanFunction.cubeVar_le_totalInf q, BooleanFunction.cubeVar_nonneg q]
      dsimp [w]; rw [hv0, Real.zero_rpow hα.ne', mul_zero, zero_div]
      exact BooleanFunction.maxCoordInf_nonneg q
    · dsimp [w]; rw [max_eq_left hd]; exact hAA_bound n d q hd hdeg hq
  refine ⟨8 * (2 : ℝ) ^ α * (2 : ℝ) ^ β / c₀, 1 + β, 2 * α, 1 + α,
    by positivity, by positivity, by positivity, by positivity, fun n t A ht ε δ hε hδ ↦ ?_⟩
  have h2t_ge : 1 ≤ 2 * t := by omega
  have hw_pos : 0 < w (2 * t) (ε ^ 2 * δ / 2) := by
    dsimp [w]; rw [max_eq_left h2t_ge]
    have ht_pos : (0 : ℝ) < ((2 * t : ℕ) : ℝ) := by exact_mod_cast h2t_ge
    positivity
  obtain ⟨T, hdepth, hgood⟩ := BooleanFunction.exists_dtree_approx_of_maxCoordInf_ge P hclosed
    (fun _ _ hq x ↦ hq x) w hw_deg hw_var hw_inf A.abs_acceptProb_le_one
    A.hasFourierDegreeLE_acceptProb hε hδ hw_pos
  refine ⟨T, hdepth.trans_eq ?_, by rwa [approxFraction_def]⟩
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  dsimp [w]; rw [max_eq_left h2t_ge, Nat.cast_mul, Nat.cast_ofNat]
  have heps : (ε ^ 2 * δ / 2) ^ α = ε ^ (2 * α) * δ ^ α / (2 : ℝ) ^ α := by
    rw [Real.div_rpow (by positivity) zero_le_two, Real.mul_rpow (sq_nonneg ε) hδ.le,
      ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le, Nat.cast_ofNat]
  rw [heps, Real.mul_rpow zero_le_two ht_pos.le, Real.rpow_add ht_pos, Real.rpow_one,
    Real.rpow_add hδ, Real.rpow_one]
  have h2α : (2 : ℝ) ^ α ≠ 0 := by positivity
  have h2β : (2 : ℝ) ^ β ≠ 0 := by positivity
  have htβ : (t : ℝ) ^ β ≠ 0 := by positivity
  have hε2α : ε ^ (2 * α) ≠ 0 := by positivity
  have hδα : δ ^ α ≠ 0 := by positivity
  field_simp [hc₀.ne', hδ.ne']; ring

end StandardQQASimulation

/-! ### Section 2: Theorem 3.4 — Aaronson–Ambainis Adaptive Simulation via Exact Degree -/

section SimAA

/-- For any restriction-closed family $P$ of polynomials bounded in $[-1, 1]$ satisfying
$w(\mathrm{fourierDeg}(q), \mathrm{Var}[q]) \le \max_i \mathrm{Inf}_i[q]$ with $w$ non-increasing in
degree and non-decreasing in variance, every $p \in P_n$ is $\varepsilon$-approximated on at least a
$1 - \delta$ fraction of inputs by a deterministic decision tree of depth at most
$4\,\mathrm{fourierDeg}(p) / (\delta\,w(\mathrm{fourierDeg}(p), \varepsilon^2 \delta / 2))$. -/
theorem exists_dtree_simAA
    (P : ∀ n : ℕ, Set ((Fin n → Bool) → ℝ)) (hclosed : BooleanFunction.IsRestrictionClosed P)
    (hbound : ∀ ⦃n : ℕ⦄ ⦃q : (Fin n → Bool) → ℝ⦄, q ∈ P n → ∀ x, |q x| ≤ 1)
    (w : ℕ → ℝ → ℝ)
    (hw_deg : ∀ ⦃d₁ d₂ : ℕ⦄ ⦃v : ℝ⦄, d₁ ≤ d₂ → 0 ≤ v → w d₂ v ≤ w d₁ v)
    (hw_var : ∀ ⦃d : ℕ⦄ ⦃v₁ v₂ : ℝ⦄, 0 ≤ v₁ → v₁ ≤ v₂ → w d v₁ ≤ w d v₂)
    (hw_inf : ∀ ⦃n : ℕ⦄ ⦃q : (Fin n → Bool) → ℝ⦄,
      q ∈ P n → w (fourierDeg q) (BooleanFunction.cubeVar q) ≤ BooleanFunction.maxCoordInf q)
    {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : p ∈ P n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hw_pos : 0 < w (fourierDeg p) (ε ^ 2 * δ / 2)) :
    ∃ T : QueryComplexity.DTree (Fin n) Bool ℝ,
      (T.depth : ℝ) ≤ 4 * (fourierDeg p : ℝ) / (δ * w (fourierDeg p) (ε ^ 2 * δ / 2)) ∧
      1 - δ ≤ approxFraction T.eval p ε := by
  have hw_inf' : ∀ ⦃m d : ℕ⦄ ⦃q : (Fin m → Bool) → ℝ⦄,
      q ∈ P m → BooleanFunction.HasFourierDegreeLE d q →
        w d (BooleanFunction.cubeVar q) ≤ BooleanFunction.maxCoordInf q := fun _ _ q hq hdeg ↦
    (hw_deg (fourierDeg_le_iff.mpr hdeg) (BooleanFunction.cubeVar_nonneg q)).trans (hw_inf hq)
  obtain ⟨T, hdepth, hgood⟩ := BooleanFunction.exists_dtree_approx_of_maxCoordInf_ge P hclosed
    hbound w hw_deg hw_var hw_inf' hp (hasFourierDegreeLE_fourierDeg p) hε hδ hw_pos
  exact ⟨T, hdepth, by rwa [approxFraction_def]⟩

end SimAA

/-! ### Section 3: Claim 3.6 — Reciprocal-Telescoping Decay Lemma -/

section ReciprocalDecay

private lemma one_div_step_ge {K : ℝ} (hK : 0 < K) {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j)
    (ha_step : ∀ j, a (j + 1) ≤ a j * (1 - a j / K)) {j : ℕ} (hpos : 0 < a (j + 1)) :
    0 < a j ∧ a j < K ∧ 1 / a j + 1 / K ≤ 1 / a (j + 1) := by
  have haj_pos : 0 < a j := by
    rcases eq_or_lt_of_le (ha_nn j) with hj0 | hj_pos
    · exfalso; have hstep := ha_step j; rw [← hj0] at hstep; linarith
    · exact hj_pos
  have hstep := ha_step j
  have hsub_pos : 0 < 1 - a j / K := pos_of_mul_pos_right (lt_of_lt_of_le hpos hstep) haj_pos.le
  have haj_lt : a j < K := (div_lt_one hK).mp (by linarith)
  have hKsub_pos : 0 < K - a j := sub_pos.mpr haj_lt
  have hfrac_eq : a j * (1 - a j / K) = a j * (K - a j) / K := by field_simp [hK.ne']
  have hrecip1 : K / (a j * (K - a j)) ≤ 1 / a (j + 1) := by
    simpa [one_div_div] using one_div_le_one_div_of_le hpos (hstep.trans_eq hfrac_eq)
  have hpart : K / (a j * (K - a j)) = 1 / a j + 1 / (K - a j) := by
    field_simp [haj_pos.ne', hKsub_pos.ne']; ring
  have hK_le : 1 / K ≤ 1 / (K - a j) :=
    one_div_le_one_div_of_le hKsub_pos (by linarith : K - a j ≤ K)
  exact ⟨haj_pos, haj_lt, by linarith⟩

private lemma one_div_a_one_ge_four_div {K : ℝ} (hK : 0 < K) {a : ℕ → ℝ}
    (ha_step : ∀ j, a (j + 1) ≤ a j * (1 - a j / K)) (hpos1 : 0 < a 1) :
    4 / K ≤ 1 / a 1 := by
  have ha1_le : a 1 ≤ K / 4 := by
    have hsq : 0 ≤ (2 * a 0 - K) ^ 2 / (4 * K) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : K / 4 - a 0 * (1 - a 0 / K) = (2 * a 0 - K) ^ 2 / (4 * K) := by
      field_simp [hK.ne']; ring
    linarith [ha_step 0]
  simpa [one_div_div] using one_div_le_one_div_of_le hpos1 ha1_le

private lemma one_div_telescope_add {K : ℝ} (hK : 0 < K) {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j)
    (ha_step : ∀ j, a (j + 1) ≤ a j * (1 - a j / K)) :
    ∀ (k : ℕ), 0 < a (k + 1) → 0 < a 1 ∧ 1 / a 1 + (k : ℝ) / K ≤ 1 / a (k + 1)
  | 0, hpos => ⟨hpos, by simp⟩
  | k + 1, hpos => by
    obtain ⟨hk_pos, _, hstep⟩ := one_div_step_ge hK ha_nn ha_step hpos
    obtain ⟨ha1_pos, hprev⟩ := one_div_telescope_add hK ha_nn ha_step k hk_pos
    exact ⟨ha1_pos, by push_cast; linarith [add_div (k : ℝ) 1 K]⟩

private lemma one_div_telescope_pos {K : ℝ} (hK : 0 < K) {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j)
    (ha_step : ∀ j, a (j + 1) ≤ a j * (1 - a j / K)) {m : ℕ} (hm : 1 ≤ m) (hpos : 0 < a m) :
    0 < a 1 ∧ 1 / a 1 + ((m - 1 : ℕ) : ℝ) / K ≤ 1 / a m := by
  have hm_eq : (m - 1) + 1 = m := by omega
  simpa [hm_eq] using one_div_telescope_add hK ha_nn ha_step (m - 1) (hm_eq.symm ▸ hpos)

/-- If $K, b > 0$ and $(a_j)_{j \in \mathbb{N}}$ is a nonnegative sequence satisfying
$a_{j+1} \le a_j (1 - a_j / K)$ for all $j$, then $a_{\lceil K / b + 1 \rceil_+} \le b$. -/
theorem rec_le_of_step_ceil {K b : ℝ} (hK : 0 < K) (hb : 0 < b) {a : ℕ → ℝ}
    (ha_nn : ∀ j, 0 ≤ a j) (ha_step : ∀ j, a (j + 1) ≤ a j * (1 - a j / K)) :
    a ⌈K / b + 1⌉₊ ≤ b := by
  let T : ℕ := ⌈K / b + 1⌉₊
  have hT_ge_one : 1 ≤ T := by
    have hge2 : 2 ≤ T := Nat.lt_ceil.mpr (by exact_mod_cast (by linarith [div_pos hK hb] :
      (1 : ℝ) < K / b + 1))
    omega
  rcases eq_or_lt_of_le (ha_nn T) with hzero | hpos
  · linarith
  · obtain ⟨ha1_pos, htel⟩ := one_div_telescope_pos hK ha_nn ha_step hT_ge_one hpos
    have hdiv_ge : 1 / b ≤ ((T - 1 : ℕ) : ℝ) / K := by
      rw [Nat.cast_sub hT_ge_one, Nat.cast_one, le_div_iff₀ hK]
      linarith [Nat.le_ceil (K / b + 1), one_div_mul_eq_div b K]
    have hrec_ge : 1 / b ≤ 1 / a T := by linarith [one_div_pos.mpr ha1_pos]
    simpa [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hb) hrec_ge

/-- When $K, b > 0$ and $(a_j)_{j \in \mathbb{N}}$ is a nonnegative sequence satisfying $a_0 \le K$
and $a_{j+1} \le a_j (1 - a_j / K)$ for all $j$, reciprocal telescoping with $1 / a_1 \ge 4 / K$
yields $a_{\lfloor K / b \rfloor_+} \le b$. -/
theorem rec_le_of_step_floor {K b : ℝ} (hK : 0 < K) (hb : 0 < b) {a : ℕ → ℝ}
    (ha_nn : ∀ j, 0 ≤ a j) (ha₀ : a 0 ≤ K)
    (ha_step : ∀ j, a (j + 1) ≤ a j * (1 - a j / K)) :
    a ⌊K / b⌋₊ ≤ b := by
  let m : ℕ := ⌊K / b⌋₊
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hKb : K < b := (div_lt_one hb).mp (Nat.floor_eq_zero.mp hm0)
    change a m ≤ b; rw [hm0]; linarith
  · rcases eq_or_lt_of_le (ha_nn m) with hzero | hpos
    · change a m ≤ b; linarith
    · obtain ⟨ha1_pos, htel⟩ := one_div_telescope_pos hK ha_nn ha_step hm_pos hpos
      have ha1_ge : 2 / K ≤ 1 / a 1 :=
        (div_le_div_of_nonneg_right (by norm_num) hK.le).trans
          (one_div_a_one_ge_four_div hK ha_step ha1_pos)
      have hcast : 2 / K + ((m - 1 : ℕ) : ℝ) / K = ((m : ℝ) + 1) / K := by
        rw [Nat.cast_sub hm_pos, Nat.cast_one]; ring
      have hdiv_ge : 1 / b ≤ ((m : ℝ) + 1) / K := by
        rw [le_div_iff₀ hK, one_div_mul_eq_div]; exact (Nat.lt_floor_add_one (K / b)).le
      have hrec_ge : 1 / b ≤ 1 / a m := by linarith
      simpa [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hb) hrec_ge

end ReciprocalDecay

/-! ### Section 4: Theorem 3.5 — Adaptive Simulation from Total-Influence Lower Bounds -/

section SimInf

private def dtreeMapIdx {I I' A O : Type*} (g : I → I') :
    QueryComplexity.DTree I A O → QueryComplexity.DTree I' A O
  | .leaf o => .leaf o
  | .node i k => .node (g i) (fun a ↦ dtreeMapIdx g (k a))

private lemma depth_dtreeMapIdx {I I' A O : Type*} [Fintype A] (g : I → I')
    (T : QueryComplexity.DTree I A O) : (dtreeMapIdx g T).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node _ _ ih => simp [dtreeMapIdx, ih]

private lemma eval_dtreeMapIdx {I I' A O : Type*} (g : I → I')
    (T : QueryComplexity.DTree I A O) (x : I' → A) :
    (dtreeMapIdx g T).eval x = T.eval (x ∘ g) := by
  induction T with
  | leaf _ => rfl
  | node _ _ ih => simp [dtreeMapIdx, ih, Function.comp_apply]

private def maxInfCoord {m : ℕ} (q : (Fin (m + 1) → Bool) → ℝ) : Fin (m + 1) :=
  (BooleanFunction.exists_coordInf_eq_maxCoordInf q).choose

private lemma coordInf_maxInfCoord {m : ℕ} (q : (Fin (m + 1) → Bool) → ℝ) :
    BooleanFunction.coordInf (maxInfCoord q) q = BooleanFunction.maxCoordInf q :=
  (BooleanFunction.exists_coordInf_eq_maxCoordInf q).choose_spec

/-- Adaptive decision tree greedily querying a coordinate attaining
`BooleanFunction.maxCoordInf` for up to $k$ steps and outputting the uniform subcube expectation at
each leaf. -/
def simInfTree : ℕ → ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → QueryComplexity.DTree (Fin n) Bool ℝ
  | 0, _, q => .leaf (BooleanFunction.cubeExpect q)
  | _ + 1, 0, q => .leaf (BooleanFunction.cubeExpect q)
  | k + 1, _ + 1, q =>
    let i := maxInfCoord q
    .node i (fun b ↦ dtreeMapIdx i.succAbove (simInfTree k (BooleanFunction.restrictCoord i b q)))

/-- Total influence $\mathrm{Inf}[p_k(x)]$ of the restricted sub-polynomial reached on input $x$
after $k$ greedy max-influence queries. -/
def remTotalInf : ℕ → ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → (Fin n → Bool) → ℝ
  | 0, _, q, _ => BooleanFunction.totalInf q
  | _ + 1, 0, q, _ => BooleanFunction.totalInf q
  | k + 1, _ + 1, q, x =>
    let i := maxInfCoord q
    remTotalInf k (BooleanFunction.restrictCoord i (x i) q) (x ∘ i.succAbove)

/-- Variance $\mathrm{Var}[p_k(x)]$ of the restricted sub-polynomial reached on input $x$ after $k$
greedy max-influence queries. -/
def remCubeVar : ℕ → ∀ {n : ℕ}, ((Fin n → Bool) → ℝ) → (Fin n → Bool) → ℝ
  | 0, _, q, _ => BooleanFunction.cubeVar q
  | _ + 1, 0, q, _ => BooleanFunction.cubeVar q
  | k + 1, _ + 1, q, x =>
    let i := maxInfCoord q
    remCubeVar k (BooleanFunction.restrictCoord i (x i) q) (x ∘ i.succAbove)

@[simp] lemma remTotalInf_zero {n : ℕ} (q : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    remTotalInf 0 q x = BooleanFunction.totalInf q := by rfl

@[simp] lemma remCubeVar_zero {n : ℕ} (q : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    remCubeVar 0 q x = BooleanFunction.cubeVar q := by rfl

/-- The greedy influence tree `simInfTree k q` has depth at most $k$. -/
theorem depth_simInfTree_le : ∀ (k : ℕ) {n : ℕ} (q : (Fin n → Bool) → ℝ),
    (simInfTree k q).depth ≤ k
  | 0, _, _ => by simp [simInfTree]
  | _ + 1, 0, _ => by simp [simInfTree]
  | k + 1, _ + 1, q => by
    change (QueryComplexity.DTree.node (maxInfCoord q) (fun b ↦ dtreeMapIdx
      (maxInfCoord q).succAbove (simInfTree k
        (BooleanFunction.restrictCoord (maxInfCoord q) b q)))).depth ≤ k + 1
    rw [QueryComplexity.DTree.depth_node]
    have hsup : (Finset.univ.sup fun b : Bool ↦ (dtreeMapIdx (maxInfCoord q).succAbove
        (simInfTree k (BooleanFunction.restrictCoord (maxInfCoord q) b q))).depth) ≤ k :=
      Finset.sup_le fun b _ ↦ (depth_dtreeMapIdx _ _).trans_le (depth_simInfTree_le k _)
    omega

private lemma remTotalInf_nonneg : ∀ (k : ℕ) {n : ℕ} (q : (Fin n → Bool) → ℝ) (x : Fin n → Bool),
    0 ≤ remTotalInf k q x
  | 0, _, q, _ => BooleanFunction.totalInf_nonneg q
  | _ + 1, 0, q, _ => BooleanFunction.totalInf_nonneg q
  | k + 1, _ + 1, _, _ => remTotalInf_nonneg k _ _

private lemma remCubeVar_le_remTotalInf :
    ∀ (k : ℕ) {n : ℕ} (q : (Fin n → Bool) → ℝ) (x : Fin n → Bool),
      remCubeVar k q x ≤ remTotalInf k q x
  | 0, _, q, _ => BooleanFunction.cubeVar_le_totalInf q
  | _ + 1, 0, q, _ => BooleanFunction.cubeVar_le_totalInf q
  | k + 1, _ + 1, _, _ => remCubeVar_le_remTotalInf k _ _

/-- Squared-$L^2$ approximation error of `simInfTree k q` is bounded by the expected residual
total influence $\mathbb{E}_x[\mathrm{remTotalInf}\,k\,q\,x]$. -/
theorem cubeExpect_simInfTree_sub_sq_le :
    ∀ (k : ℕ) {n : ℕ} (q : (Fin n → Bool) → ℝ),
      BooleanFunction.cubeExpect (fun x ↦ ((simInfTree k q).eval x - q x) ^ 2) ≤
        BooleanFunction.cubeExpect (remTotalInf k q)
  | 0, _, q => by
    rw [show BooleanFunction.cubeExpect (fun x ↦ ((simInfTree 0 q).eval x - q x) ^ 2) =
        BooleanFunction.cubeVar q from (congrArg BooleanFunction.cubeExpect
          (funext fun _ ↦ by simp [simInfTree]; ring)).trans (BooleanFunction.cubeVar_def q).symm,
      show BooleanFunction.cubeExpect (remTotalInf 0 q) = BooleanFunction.totalInf q from
        BooleanFunction.cubeExpect_const _]
    exact BooleanFunction.cubeVar_le_totalInf q
  | k + 1, 0, q => by
    rw [show BooleanFunction.cubeExpect (fun x ↦ ((simInfTree (k + 1) q).eval x - q x) ^ 2) =
        BooleanFunction.cubeVar q from (congrArg BooleanFunction.cubeExpect
          (funext fun _ ↦ by simp [simInfTree]; ring)).trans (BooleanFunction.cubeVar_def q).symm,
      show BooleanFunction.cubeExpect (remTotalInf (k + 1) q) = BooleanFunction.totalInf q from
        BooleanFunction.cubeExpect_const _]
    exact BooleanFunction.cubeVar_le_totalInf q
  | k + 1, _ + 1, q => by
    let i := maxInfCoord q
    let sqErr : (Fin (_ + 1) → Bool) → ℝ := fun x ↦ ((simInfTree (k + 1) q).eval x - q x) ^ 2
    have hrest_sq : ∀ b : Bool, BooleanFunction.restrictCoord i b sqErr =
        fun y ↦ ((simInfTree k (BooleanFunction.restrictCoord i b q)).eval y -
          BooleanFunction.restrictCoord i b q y) ^ 2 := fun b ↦ funext fun y ↦ by
      have hev : (simInfTree (k + 1) q).eval (i.insertNth b y) =
          (simInfTree k (BooleanFunction.restrictCoord i b q)).eval y := by
        simp [simInfTree, i, eval_dtreeMapIdx]
      simp [sqErr, BooleanFunction.restrictCoord_apply, hev]
    have hrest_rem : ∀ b : Bool, BooleanFunction.restrictCoord i b (remTotalInf (k + 1) q) =
        remTotalInf k (BooleanFunction.restrictCoord i b q) := fun b ↦ funext fun y ↦ by
      simp [remTotalInf, i, BooleanFunction.restrictCoord_apply]
    change BooleanFunction.cubeExpect sqErr ≤ BooleanFunction.cubeExpect (remTotalInf (k + 1) q)
    rw [← BooleanFunction.cubeExpect_restrictCoord_avg i sqErr,
      ← BooleanFunction.cubeExpect_restrictCoord_avg i (remTotalInf (k + 1) q),
      hrest_sq false, hrest_sq true, hrest_rem false, hrest_rem true]
    linarith [cubeExpect_simInfTree_sub_sq_le k (BooleanFunction.restrictCoord i false q),
      cubeExpect_simInfTree_sub_sq_le k (BooleanFunction.restrictCoord i true q)]

private lemma fourierDeg_restrictCoord_le {m : ℕ} (i : Fin (m + 1)) (b : Bool)
    (q : (Fin (m + 1) → Bool) → ℝ) :
    fourierDeg (BooleanFunction.restrictCoord i b q) ≤ fourierDeg q :=
  fourierDeg_le_iff.mpr ((hasFourierDegreeLE_fourierDeg q).restrictCoord i b)

private lemma totalInf_fin_zero (q : (Fin 0 → Bool) → ℝ) : BooleanFunction.totalInf q = 0 := by
  rw [BooleanFunction.totalInf_def]; simp

private lemma cubeExpect_remTotalInf_step_sq
    {P : ∀ n : ℕ, Set ((Fin n → Bool) → ℝ)} (hclosed : BooleanFunction.IsRestrictionClosed P)
    {w : ℕ → ℝ} (hw_mono : Monotone w) (hw_pos : ∀ d, 0 < w d)
    (hw_inf : ∀ ⦃n : ℕ⦄ ⦃q : (Fin n → Bool) → ℝ⦄,
      q ∈ P n → (BooleanFunction.totalInf q) ^ 2 / w (fourierDeg q) ≤
        BooleanFunction.maxCoordInf q) {d : ℕ} :
    ∀ (k : ℕ) {n : ℕ} {q : (Fin n → Bool) → ℝ}, q ∈ P n → fourierDeg q ≤ d →
      BooleanFunction.cubeExpect (remTotalInf (k + 1) q) ≤
        BooleanFunction.cubeExpect (remTotalInf k q) -
          BooleanFunction.cubeExpect (fun x ↦ (remTotalInf k q x) ^ 2) / w d
  | 0, 0, q, _, _ => by
    rw [show remTotalInf 0 q = fun _ ↦ 0 from funext fun _ ↦ totalInf_fin_zero q,
      show remTotalInf 1 q = fun _ ↦ 0 from funext fun _ ↦ totalInf_fin_zero q]
    simp [BooleanFunction.cubeExpect_const]
  | 0, m + 1, q, hq, hdeg => by
    let i := maxInfCoord q
    have hrest : ∀ b : Bool, BooleanFunction.restrictCoord i b (remTotalInf 1 q) =
        fun _ ↦ BooleanFunction.totalInf (BooleanFunction.restrictCoord i b q) :=
      fun b ↦ funext fun y ↦ by simp [remTotalInf, i, BooleanFunction.restrictCoord_apply]
    rw [← BooleanFunction.cubeExpect_restrictCoord_avg i (remTotalInf 1 q),
      hrest false, hrest true, BooleanFunction.cubeExpect_const, BooleanFunction.cubeExpect_const,
      BooleanFunction.totalInf_restrictCoord_avg i q, coordInf_maxInfCoord q]
    have h0 : remTotalInf 0 q = fun _ ↦ BooleanFunction.totalInf q := rfl
    rw [h0, BooleanFunction.cubeExpect_const, BooleanFunction.cubeExpect_const]
    linarith [(div_le_div_of_nonneg_left (sq_nonneg _) (hw_pos (fourierDeg q))
      (hw_mono hdeg)).trans (hw_inf hq)]
  | k + 1, 0, q, _, _ => by
    rw [show remTotalInf (k + 1) q = fun _ ↦ 0 from funext fun _ ↦ totalInf_fin_zero q,
      show remTotalInf (k + 2) q = fun _ ↦ 0 from funext fun _ ↦ totalInf_fin_zero q]
    simp [BooleanFunction.cubeExpect_const]
  | k + 1, m + 1, q, hq, hdeg => by
    let i := maxInfCoord q
    have hrest2 : ∀ b : Bool, BooleanFunction.restrictCoord i b (remTotalInf (k + 2) q) =
        remTotalInf (k + 1) (BooleanFunction.restrictCoord i b q) :=
      fun b ↦ funext fun _ ↦ by simp [remTotalInf, i, BooleanFunction.restrictCoord_apply]
    have hrest1 : ∀ b : Bool, BooleanFunction.restrictCoord i b (remTotalInf (k + 1) q) =
        remTotalInf k (BooleanFunction.restrictCoord i b q) :=
      fun b ↦ funext fun _ ↦ by simp [remTotalInf, i, BooleanFunction.restrictCoord_apply]
    let sqFun : (Fin (m + 1) → Bool) → ℝ := fun x ↦ (remTotalInf (k + 1) q x) ^ 2
    have hrest_sq : ∀ b : Bool, BooleanFunction.restrictCoord i b sqFun =
        fun y ↦ (remTotalInf k (BooleanFunction.restrictCoord i b q) y) ^ 2 :=
      fun b ↦ funext fun _ ↦ by simp [sqFun, remTotalInf, i, BooleanFunction.restrictCoord_apply]
    have hclosed_iff := BooleanFunction.isRestrictionClosed_iff.mp hclosed
    have ih0 := cubeExpect_remTotalInf_step_sq hclosed hw_mono hw_pos hw_inf k
      (hclosed_iff hq i false) ((fourierDeg_restrictCoord_le i false q).trans hdeg)
    have ih1 := cubeExpect_remTotalInf_step_sq hclosed hw_mono hw_pos hw_inf k
      (hclosed_iff hq i true) ((fourierDeg_restrictCoord_le i true q).trans hdeg)
    change BooleanFunction.cubeExpect (remTotalInf (k + 2) q) ≤
      BooleanFunction.cubeExpect (remTotalInf (k + 1) q) - BooleanFunction.cubeExpect sqFun / w d
    rw [← BooleanFunction.cubeExpect_restrictCoord_avg i (remTotalInf (k + 2) q),
      ← BooleanFunction.cubeExpect_restrictCoord_avg i (remTotalInf (k + 1) q),
      ← BooleanFunction.cubeExpect_restrictCoord_avg i sqFun,
      hrest2 false, hrest2 true, hrest1 false, hrest1 true, hrest_sq false, hrest_sq true]
    let E : Bool → ℝ := fun b ↦ BooleanFunction.cubeExpect fun y ↦
      (remTotalInf k (BooleanFunction.restrictCoord i b q) y) ^ 2
    have hdiv : (E false + E true) / 2 / w d = (E false / w d + E true / w d) / 2 := by ring
    dsimp [E] at hdiv; linarith

private lemma cubeExpect_remTotalInf_step
    {P : ∀ n : ℕ, Set ((Fin n → Bool) → ℝ)} (hclosed : BooleanFunction.IsRestrictionClosed P)
    {w : ℕ → ℝ} (hw_mono : Monotone w) (hw_pos : ∀ d, 0 < w d)
    (hw_inf : ∀ ⦃n : ℕ⦄ ⦃q : (Fin n → Bool) → ℝ⦄,
      q ∈ P n → (BooleanFunction.totalInf q) ^ 2 / w (fourierDeg q) ≤
        BooleanFunction.maxCoordInf q)
    {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : p ∈ P n) (k : ℕ) :
    BooleanFunction.cubeExpect (remTotalInf (k + 1) p) ≤
      BooleanFunction.cubeExpect (remTotalInf k p) *
        (1 - BooleanFunction.cubeExpect (remTotalInf k p) / w (fourierDeg p)) := by
  have hstep := cubeExpect_remTotalInf_step_sq hclosed hw_mono hw_pos hw_inf k hp le_rfl
  have hjensen : (BooleanFunction.cubeExpect (remTotalInf k p)) ^ 2 ≤
      BooleanFunction.cubeExpect (fun x ↦ (remTotalInf k p x) ^ 2) := by
    have hvar := BooleanFunction.cubeVar_nonneg (remTotalInf k p)
    rw [BooleanFunction.cubeVar_eq_sub] at hvar; linarith
  have hdiv := div_le_div_of_nonneg_right hjensen (hw_pos (fourierDeg p)).le
  linarith [show BooleanFunction.cubeExpect (remTotalInf k p) *
      (1 - BooleanFunction.cubeExpect (remTotalInf k p) / w (fourierDeg p)) =
      BooleanFunction.cubeExpect (remTotalInf k p) -
        (BooleanFunction.cubeExpect (remTotalInf k p)) ^ 2 / w (fourierDeg p) by ring]

/-- Expected residual total-influence bound: after
$m = \lfloor 4 w(\mathrm{fourierDeg}(p)) / (\delta^2 \varepsilon^2) \rfloor_+$ adaptive queries,
$\mathbb{E}_x[\mathrm{Inf}[p_m(x)]] \le \varepsilon^2 \delta^2 / 4$. -/
theorem cubeExpect_remTotalInf_le
    (P : ∀ n : ℕ, Set ((Fin n → Bool) → ℝ)) (hclosed : BooleanFunction.IsRestrictionClosed P)
    (w : ℕ → ℝ) (hw_mono : Monotone w) (hw_pos : ∀ d, 0 < w d)
    (hw_inf : ∀ ⦃n : ℕ⦄ ⦃q : (Fin n → Bool) → ℝ⦄,
      q ∈ P n → (BooleanFunction.totalInf q) ^ 2 / w (fourierDeg q) ≤
        BooleanFunction.maxCoordInf q)
    {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : p ∈ P n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let m := ⌊4 * w (fourierDeg p) / (δ ^ 2 * ε ^ 2)⌋₊
    BooleanFunction.cubeExpect (remTotalInf m p) ≤ ε ^ 2 * δ ^ 2 / 4 := by
  let K : ℝ := w (fourierDeg p)
  let b : ℝ := ε ^ 2 * δ ^ 2 / 4
  have hK : 0 < K := hw_pos (fourierDeg p)
  let a : ℕ → ℝ := fun j ↦ BooleanFunction.cubeExpect (remTotalInf j p)
  have ha₀ : a 0 ≤ K := by
    rw [show a 0 = BooleanFunction.totalInf p from BooleanFunction.cubeExpect_const _]
    rcases eq_or_lt_of_le (BooleanFunction.totalInf_nonneg p) with h0 | hpos
    · linarith
    · have hmul := (div_le_iff₀ hK).mp
        ((hw_inf hp).trans (BooleanFunction.maxCoordInf_le_totalInf p))
      nlinarith
  have hrec := rec_le_of_step_floor hK (by positivity : 0 < b)
    (fun j ↦ BooleanFunction.cubeExpect_nonneg (remTotalInf_nonneg j p)) ha₀
    (cubeExpect_remTotalInf_step hclosed hw_mono hw_pos hw_inf hp)
  have hm_eq : ⌊4 * K / (δ ^ 2 * ε ^ 2)⌋₊ = ⌊K / b⌋₊ := by
    congr 1; dsimp [b]; field_simp [hε.ne', hδ.ne']
  dsimp only; rw [hm_eq]; exact hrec

/-- At depth $m = \lfloor 4 w(\mathrm{fourierDeg}(p)) / (\delta^2 \varepsilon^2) \rfloor_+$, at
least a $1 - \delta / 2$ fraction of inputs satisfy
$\mathrm{Inf}[p_m(x)] \le \delta \varepsilon^2 / 2$. -/
theorem one_sub_half_le_prob_remTotalInf_le
    (P : ∀ n : ℕ, Set ((Fin n → Bool) → ℝ)) (hclosed : BooleanFunction.IsRestrictionClosed P)
    (w : ℕ → ℝ) (hw_mono : Monotone w) (hw_pos : ∀ d, 0 < w d)
    (hw_inf : ∀ ⦃n : ℕ⦄ ⦃q : (Fin n → Bool) → ℝ⦄,
      q ∈ P n → (BooleanFunction.totalInf q) ^ 2 / w (fourierDeg q) ≤
        BooleanFunction.maxCoordInf q)
    {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : p ∈ P n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let m := ⌊4 * w (fourierDeg p) / (δ ^ 2 * ε ^ 2)⌋₊
    1 - δ / 2 ≤ BooleanFunction.cubeExpect (fun x ↦
      by classical exact if remTotalInf m p x ≤ δ * ε ^ 2 / 2 then 1 else 0) := by
  classical
  let m : ℕ := ⌊4 * w (fourierDeg p) / (δ ^ 2 * ε ^ 2)⌋₊
  have hexp_le := cubeExpect_remTotalInf_le P hclosed w hw_mono hw_pos hw_inf hp hε hδ
  let τ : ℝ := δ * ε ^ 2 / 2
  have hτ : 0 < τ := by positivity
  have hpt : ∀ x : Fin n → Bool,
      τ * (1 - if remTotalInf m p x ≤ τ then (1 : ℝ) else 0) ≤ remTotalInf m p x := fun x ↦ by
    split_ifs with hle <;> [simp [remTotalInf_nonneg m p x]; linarith [not_le.mp hle]]
  have hmarkov := (BooleanFunction.cubeExpect_mono hpt).trans hexp_le
  rw [BooleanFunction.cubeExpect_smul, BooleanFunction.cubeExpect_sub,
    BooleanFunction.cubeExpect_const] at hmarkov
  have hprod : τ * (1 - BooleanFunction.cubeExpect
      (fun x ↦ if remTotalInf m p x ≤ τ then (1 : ℝ) else 0)) ≤ τ * (δ / 2) := by
    linarith [show ε ^ 2 * δ ^ 2 / 4 = τ * (δ / 2) by dsimp [τ]; ring]
  have hle := le_of_mul_le_mul_left hprod hτ
  dsimp only; linarith

/-- At depth $m = \lfloor 4 w(\mathrm{fourierDeg}(p)) / (\delta^2 \varepsilon^2) \rfloor_+$, at
least a $1 - \delta / 2$ fraction of inputs satisfy
$\mathrm{Var}[p_m(x)] \le \delta \varepsilon^2 / 2$. -/
theorem one_sub_half_le_prob_remCubeVar_le
    (P : ∀ n : ℕ, Set ((Fin n → Bool) → ℝ)) (hclosed : BooleanFunction.IsRestrictionClosed P)
    (w : ℕ → ℝ) (hw_mono : Monotone w) (hw_pos : ∀ d, 0 < w d)
    (hw_inf : ∀ ⦃n : ℕ⦄ ⦃q : (Fin n → Bool) → ℝ⦄,
      q ∈ P n → (BooleanFunction.totalInf q) ^ 2 / w (fourierDeg q) ≤
        BooleanFunction.maxCoordInf q)
    {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : p ∈ P n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let m := ⌊4 * w (fourierDeg p) / (δ ^ 2 * ε ^ 2)⌋₊
    1 - δ / 2 ≤ BooleanFunction.cubeExpect (fun x ↦
      by classical exact if remCubeVar m p x ≤ δ * ε ^ 2 / 2 then 1 else 0) := by
  classical
  let m : ℕ := ⌊4 * w (fourierDeg p) / (δ ^ 2 * ε ^ 2)⌋₊
  have hinf := one_sub_half_le_prob_remTotalInf_le P hclosed w hw_mono hw_pos hw_inf hp hε hδ
  dsimp only at hinf ⊢
  refine hinf.trans (BooleanFunction.cubeExpect_mono fun x ↦ ?_)
  have hvar_le := remCubeVar_le_remTotalInf m p x
  split_ifs with h₁ h₂ <;> linarith

/-- For any restriction-closed family $P$ of polynomials and any monotone positive function
$w : \mathbb{N} \to \mathbb{R}$ satisfying
$\mathrm{Inf}[q]^2 / w(\mathrm{fourierDeg}(q)) \le \max_i \mathrm{Inf}_i[q]$ on $P$, every
$p \in P_n$ is $\varepsilon$-approximated on at least a $1 - \delta$ fraction of inputs by a
deterministic decision tree of depth at most
$4\,w(\mathrm{fourierDeg}(p)) / (\delta^2 \varepsilon^2)$.

Note that no uniform bound $|q(x)| \le 1$ is needed: $\max_i \mathrm{Inf}_i[p] \le \mathrm{Inf}[p]$
already implies $\mathrm{Inf}[p] \le w(\mathrm{fourierDeg}(p))$. -/
theorem exists_dtree_simInf
    (P : ∀ n : ℕ, Set ((Fin n → Bool) → ℝ)) (hclosed : BooleanFunction.IsRestrictionClosed P)
    (w : ℕ → ℝ) (hw_mono : Monotone w) (hw_pos : ∀ d, 0 < w d)
    (hw_inf : ∀ ⦃n : ℕ⦄ ⦃q : (Fin n → Bool) → ℝ⦄,
      q ∈ P n → (BooleanFunction.totalInf q) ^ 2 / w (fourierDeg q) ≤
        BooleanFunction.maxCoordInf q)
    {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : p ∈ P n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ T : QueryComplexity.DTree (Fin n) Bool ℝ,
      (T.depth : ℝ) ≤ 4 * w (fourierDeg p) / (δ ^ 2 * ε ^ 2) ∧
      1 - δ ≤ approxFraction T.eval p ε := by
  have hB_pos : 0 < 4 * w (fourierDeg p) / (δ ^ 2 * ε ^ 2) := by
    have hw := hw_pos (fourierDeg p); positivity
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨.leaf 0, ?_, ?_⟩
    · rw [QueryComplexity.DTree.depth_leaf, Nat.cast_zero]; exact hB_pos.le
    · linarith [approxFraction_nonneg (QueryComplexity.DTree.leaf 0 :
        QueryComplexity.DTree (Fin n) Bool ℝ).eval p ε]
  · have hδ_lt : δ < 1 := not_le.mp hδ1
    let m : ℕ := ⌊4 * w (fourierDeg p) / (δ ^ 2 * ε ^ 2)⌋₊
    refine ⟨simInfTree m p, ?_, ?_⟩
    · exact (Nat.cast_le.mpr (depth_simInfTree_le m p)).trans (Nat.floor_le hB_pos.le)
    · have hl2_inf := (cubeExpect_simInfTree_sub_sq_le m p).trans
        (cubeExpect_remTotalInf_le P hclosed w hw_mono hw_pos hw_inf hp hε hδ)
      have hδ_sq : δ ^ 2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_right hδ.le hδ_lt.le
      have hscale : ε ^ 2 * δ ^ 2 / 4 ≤ ε ^ 2 * δ := by
        simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (by linarith : δ ^ 2 / 4 ≤ δ)
          (sq_nonneg ε)
      exact one_sub_le_approxFraction_of_cubeExpect_sq_le hε (hl2_inf.trans hscale)

end SimInf

/-! ### Section 5: Theorem 1.4 — Junta Approximation and Non-Adaptive Simulation -/

section SqrtInfluenceSimulation

private lemma sum_not_subset_fourierCoeff_sq_le_sum_coordInf {ι : Type*} [Fintype ι]
    [DecidableEq ι] (J : Finset ι) (p : (ι → Bool) → ℝ) :
    (∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ ¬ A ⊆ J),
        BooleanFunction.fourierCoeff p A ^ 2) ≤
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∉ J), BooleanFunction.coordInf i p := by
  have hrhs : (∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∉ J), BooleanFunction.coordInf i p) =
      ∑ A : Finset ι,
        ((A.filter (fun i : ι ↦ i ∉ J)).card : ℝ) * BooleanFunction.fourierCoeff p A ^ 2 := by
    simp_rw [BooleanFunction.coordInf_eq_sum_fourierCoeff_sq, Finset.sum_filter]
    have hpush : (∑ i : ι, if i ∉ J then
          (∑ A : Finset ι, if i ∈ A then BooleanFunction.fourierCoeff p A ^ 2 else 0) else 0) =
        ∑ i : ι, ∑ A : Finset ι,
          (if i ∈ A ∧ i ∉ J then (1 : ℝ) else 0) * BooleanFunction.fourierCoeff p A ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hiJ : i ∈ J
      · simp [hiJ]
      · simp only [hiJ, not_false_eq_true, ↓reduceIte]
        exact Finset.sum_congr rfl fun A _ ↦ by by_cases hiA : i ∈ A <;> simp [hiA]
    rw [hpush, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.sum_mul]; congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext i; simp
  rw [Finset.sum_filter, hrhs]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  by_cases hsub : A ⊆ J
  · simp only [hsub, not_true_eq_false, ↓reduceIte]
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · simp only [hsub, not_false_eq_true, ↓reduceIte]
    obtain ⟨i, hiA, hiJ⟩ := Finset.not_subset.mp hsub
    have h1 : (1 : ℝ) ≤ ((A.filter (fun j : ι ↦ j ∉ J)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiA, hiJ⟩⟩
    simpa [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- For any $p : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ and $\varepsilon, \delta > 0$, there
exist $J \subseteq \iota$ of cardinality at most
$(\sum_i \sqrt{\mathrm{Inf}_i[p]})^2 / (\varepsilon^2 \delta)$ and a $J$-junta $q$ satisfying
$\mathbb{E}_x[(q(x) - p(x))^2] \le \varepsilon^2 \delta$. -/
theorem exists_junta_l2_of_sqrt_coordInf {ι : Type*} [Fintype ι] (p : (ι → Bool) → ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (J : Finset ι) (q : (ι → Bool) → ℝ),
      BooleanFunction.DependsOnlyOn J q ∧
      (J.card : ℝ) ≤ (∑ i : ι, Real.sqrt (BooleanFunction.coordInf i p)) ^ 2 / (ε ^ 2 * δ) ∧
      BooleanFunction.cubeExpect (fun x ↦ (q x - p x) ^ 2) ≤ ε ^ 2 * δ := by
  classical
  let S : ℝ := ∑ i : ι, Real.sqrt (BooleanFunction.coordInf i p)
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      Real.sqrt_nonneg (BooleanFunction.coordInf i p)) with hS0 | hS_pos
  · refine ⟨∅, BooleanFunction.juntaProj ∅ p, BooleanFunction.dependsOnlyOn_juntaProj ∅ p, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.cast_zero]; positivity
    · have hsqrt0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Real.sqrt_nonneg (BooleanFunction.coordInf i p)).mp hS0.symm
      have htot0 : BooleanFunction.totalInf p = 0 := by
        rw [BooleanFunction.totalInf_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← Real.sq_sqrt (BooleanFunction.coordInf_nonneg i p),
          hsqrt0 i (Finset.mem_univ i), sq, zero_mul]
      have hvar0 : BooleanFunction.cubeVar p = 0 :=
        le_antisymm ((BooleanFunction.cubeVar_le_totalInf p).trans_eq htot0)
          (BooleanFunction.cubeVar_nonneg p)
      have hl2 : BooleanFunction.cubeExpect
          (fun x ↦ (BooleanFunction.juntaProj ∅ p x - p x) ^ 2) = BooleanFunction.cubeVar p := by
        rw [BooleanFunction.cubeVar_def]
        exact congrArg BooleanFunction.cubeExpect (funext fun x ↦ by
          rw [BooleanFunction.juntaProj_empty]; ring)
      rw [hl2, hvar0]; positivity
  · have hS_ne : S ≠ 0 := hS_pos.ne'
    let τ : ℝ := ε ^ 2 * δ / S
    have hτ_pos : 0 < τ := by positivity
    let J : Finset ι := Finset.univ.filter (fun j : ι ↦
      τ ≤ Real.sqrt (BooleanFunction.coordInf j p))
    refine ⟨J, BooleanFunction.juntaProj J p, BooleanFunction.dependsOnlyOn_juntaProj J p, ?_, ?_⟩
    · have hmul : (J.card : ℝ) * τ ≤ S := by
        calc (J.card : ℝ) * τ = ∑ _ ∈ J, τ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ J, Real.sqrt (BooleanFunction.coordInf j p) :=
              Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
          _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ Real.sqrt_nonneg _
      rw [le_div_iff₀ (by positivity : 0 < ε ^ 2 * δ)]
      have h1 := mul_le_mul_of_nonneg_right hmul hS_pos.le
      have h2 : (J.card : ℝ) * τ * S = (J.card : ℝ) * (ε ^ 2 * δ) := by
        dsimp [τ]; rw [mul_assoc, div_mul_cancel₀ _ hS_ne]
      nlinarith
    · rw [show BooleanFunction.cubeExpect
          (fun x ↦ (BooleanFunction.juntaProj J p x - p x) ^ 2) =
          BooleanFunction.cubeExpect (fun x ↦ (p x - BooleanFunction.juntaProj J p x) ^ 2) from
          congrArg BooleanFunction.cubeExpect (funext fun _ ↦ by ring),
        BooleanFunction.cubeExpect_sub_juntaProj_sq J p]
      refine (sum_not_subset_fourierCoeff_sq_le_sum_coordInf J p).trans ?_
      calc ∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∉ J), BooleanFunction.coordInf i p
          ≤ ∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∉ J),
              τ * Real.sqrt (BooleanFunction.coordInf i p) :=
            Finset.sum_le_sum fun i hi ↦ by
              have hlt : Real.sqrt (BooleanFunction.coordInf i p) ≤ τ :=
                le_of_not_ge (by have hm := (Finset.mem_filter.mp hi).2; simpa [J] using hm)
              calc BooleanFunction.coordInf i p
                  = Real.sqrt (BooleanFunction.coordInf i p) *
                      Real.sqrt (BooleanFunction.coordInf i p) :=
                    (Real.mul_self_sqrt (BooleanFunction.coordInf_nonneg i p)).symm
                _ ≤ τ * Real.sqrt (BooleanFunction.coordInf i p) :=
                    mul_le_mul_of_nonneg_right hlt (Real.sqrt_nonneg _)
        _ = τ * ∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∉ J),
              Real.sqrt (BooleanFunction.coordInf i p) := (Finset.mul_sum _ _ _).symm
        _ ≤ τ * S := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ Real.sqrt_nonneg _) hτ_pos.le
        _ = ε ^ 2 * δ := div_mul_cancel₀ _ hS_ne

/-- For any $p : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ and $\varepsilon, \delta > 0$, there
exists a deterministic non-adaptive classical query algorithm making at most
$(\sum_i \sqrt{\mathrm{Inf}_i[p]})^2 / (\varepsilon^2 \delta)$ queries that
$\varepsilon$-approximates $p$ on at least a $1 - \delta$ fraction of inputs. -/
theorem exists_nonAdaptiveDet_of_sqrt_coordInf {ι : Type*} [Fintype ι] (p : (ι → Bool) → ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ A : NonAdaptiveDetQueryAlg ι ℝ,
      (A.numQueries : ℝ) ≤
        (∑ i : ι, Real.sqrt (BooleanFunction.coordInf i p)) ^ 2 / (ε ^ 2 * δ) ∧
      1 - δ ≤ approxFraction A.eval p ε := by
  obtain ⟨J, q, hdep, hcard, hl2⟩ := exists_junta_l2_of_sqrt_coordInf p hε hδ
  refine ⟨NonAdaptiveDetQueryAlg.ofJunta J q, ?_, ?_⟩
  · rw [NonAdaptiveDetQueryAlg.numQueries_ofJunta]; exact hcard
  · rw [show (NonAdaptiveDetQueryAlg.ofJunta J q).eval = q from
      funext (NonAdaptiveDetQueryAlg.eval_ofJunta hdep)]
    exact one_sub_le_approxFraction_of_cubeExpect_sq_le hε hl2

end SqrtInfluenceSimulation

end Papers.arxiv_2609_05201
