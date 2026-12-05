module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei
   Yan, "The sharp threshold for rainbow stackings of random edge‐colourings", arXiv:2606.31376,
   https://arxiv.org/abs/2606.31376v1, DOI: https://doi.org/10.1112/blms.70522. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31376.TreeReduction

/-!
# Near-Endpoint Tree Defect Ordering, Suffix Positivity, and Asymptotic Vanishing

Formalization of the second half of Section 5.3 (The hard case I: near the identity endpoint) of
*The sharp threshold for rainbow stackings of random edge-colourings* by Hong Liu, Guorui Ma,
Yangrui Xiang, and Zhifei Yan (`rainbow_stacking.tex`,
lines 674–745).

## Main declarations

- **Near-endpoint defect finset & weight deficit**: `nearEndpointDefects`,
  `mem_nearEndpointDefects_iff`,
  `nearEndpointDefects_subset_admissibleTreeDefects`,
  `sum_admissibleTreeDefects_eq_nearEndpoint_add_filter`,
  `defectLoss`,
  `choose_sub_add_cast_eq_edgeCount_sub_defectLoss`,
  `treeDefectWeight_cast_eq_edgeCount_sub_defectLoss`.
- **Interval gap & monotone moved-vertex ordering**: `defectLoss_lt_of_lt`,
  `choose_sub_add_lt_of_lt`,
  `monotone_moved_of_mem_nearEndpointDefects`,
  `eventually_three_mul_movedCutoffY_add_two_le_two_mul`.
- **Endpoint ratio bound & transposition geometric sum**: `nearEndpointCoeff`,
  `monotoneMovedProfiles`, `mem_monotoneMovedProfiles_iff`,
  `factorial_div_factorial_sub_le_exp`,
  `treeDefectTerm_le_of_mem_nearEndpointDefects`,
  `sum_Iic_exp_div_two_pow_factorial_le_four`,
  `nearEndpoint_treeDefectSum_le`.
- **Difference coordinates & positive suffix sums**: `movedDiff`,
  `sum_movedDiff_le_eq`, `movedDiff_injOn_monotoneMovedProfiles`,
  `sum_mul_eq_sum_movedDiff_mul_suffix`,
  `sum_monotoneMovedProfiles_exp_le`,
  `tendsto_suffixSum_nearEndpointCoeff_div_log`,
  `eventually_log_two_le_suffixSum_nearEndpointCoeff`.
- **Near-endpoint asymptotic vanishing & witnesses**:
  `tendsto_nearEndpoint_treeDefectSum_zero`,
  `tendsto_filter_admissibleTreeDefects_nearEndpoint_zero`,
  `tendsto_mul_nearEndpoint_treeDefectSum_zero`,
  `tendsto_mul_filter_admissibleTreeDefects_nearEndpoint_zero`,
  `exists_mem_nearEndpointDefects`,
  `exists_notMem_nearEndpointDefects`,
  `exists_mem_admissibleTreeDefects_notMem_nearEndpointDefects`.

## Source correspondence

- Section 5.3 (`\label{subsec:hard_regime_near}`, lines 674–745):
  - `\label{eq:defect-ordering-detailed}`: `defectLoss`,
    `choose_sub_add_cast_eq_edgeCount_sub_defectLoss`, `defectLoss_lt_of_lt`,
    `choose_sub_add_lt_of_lt`, `monotone_moved_of_mem_nearEndpointDefects`.
  - `\label{eq:endpoint-sum-repaired}`: `nearEndpointCoeff`, `monotoneMovedProfiles`,
    `factorial_div_factorial_sub_le_exp`, `treeDefectTerm_le_of_mem_nearEndpointDefects`,
    `sum_Iic_exp_div_two_pow_factorial_le_four`, `nearEndpoint_treeDefectSum_le`.
  - `\label{eq:suffix-positive-repaired}`: `movedDiff`, `sum_movedDiff_le_eq`,
    `sum_mul_eq_sum_movedDiff_mul_suffix`, `sum_monotoneMovedProfiles_exp_le`,
    `tendsto_suffixSum_nearEndpointCoeff_div_log`,
    `eventually_log_two_le_suffixSum_nearEndpointCoeff`.
  - `\label{lem:near-endpoint-contribution-detailed}`: `nearEndpointDefects`,
    `tendsto_nearEndpoint_treeDefectSum_zero`,
    `tendsto_filter_admissibleTreeDefects_nearEndpoint_zero`,
    `tendsto_mul_nearEndpoint_treeDefectSum_zero`,
    `tendsto_mul_filter_admissibleTreeDefects_nearEndpoint_zero`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2606_31376

/-! ### 1. Near-Endpoint Defect Finset and Weight Deficit $D(s, t)$ -/

section NearEndpointDefs

/-- Finite set of near-endpoint admissible tree defect profiles $(f_j, t_j)_{j \in \mathrm{Fin}\,d}$
in which every edge fixes at least $n - y(n)$ vertices (`n - movedCutoffY n ≤ (ft j).1`). -/
noncomputable def nearEndpointDefects (d n : ℕ) : Finset (Fin d → ℕ × ℕ) :=
  (admissibleTreeDefects d n).filter fun ft ↦ ∀ j : Fin d, n - movedCutoffY n ≤ (ft j).1

theorem nearEndpointDefects_def (d n : ℕ) :
    nearEndpointDefects d n =
      (admissibleTreeDefects d n).filter fun ft ↦
        ∀ j : Fin d, n - movedCutoffY n ≤ (ft j).1 := by rfl

/-- Membership characterization of `nearEndpointDefects d n`. -/
@[simp, grind =]
theorem mem_nearEndpointDefects_iff {d n : ℕ} {ft : Fin d → ℕ × ℕ} :
    ft ∈ nearEndpointDefects d n ↔
      ft ∈ admissibleTreeDefects d n ∧ ∀ j : Fin d, n - movedCutoffY n ≤ (ft j).1 := by
  rw [nearEndpointDefects_def, Finset.mem_filter]

/-- Every near-endpoint tree defect profile is an admissible tree defect profile. -/
theorem nearEndpointDefects_subset_admissibleTreeDefects (d n : ℕ) :
    nearEndpointDefects d n ⊆ admissibleTreeDefects d n := by
  rw [nearEndpointDefects_def]; exact Finset.filter_subset _ _

/-- Exact partition of any sum over `admissibleTreeDefects d n` into the near-endpoint regime
`nearEndpointDefects d n` and its complement where some edge fixes fewer than $n - y(n)$
vertices. -/
theorem sum_admissibleTreeDefects_eq_nearEndpoint_add_filter {d n : ℕ}
    (g : (Fin d → ℕ × ℕ) → ℝ) :
    ∑ ft ∈ admissibleTreeDefects d n, g ft =
      (∑ ft ∈ nearEndpointDefects d n, g ft) +
        ∑ ft ∈ (admissibleTreeDefects d n).filter
            (fun ft ↦ ∃ j : Fin d, (ft j).1 < n - movedCutoffY n), g ft := by
  rw [nearEndpointDefects_def]
  have hnot :
      (admissibleTreeDefects d n).filter (fun ft ↦ ∃ j : Fin d, (ft j).1 < n - movedCutoffY n) =
        (admissibleTreeDefects d n).filter
          (fun ft ↦ ¬ ∀ j : Fin d, n - movedCutoffY n ≤ (ft j).1) := by
    ext ft; simp only [Finset.mem_filter, not_forall, not_le]
  rw [hnot, Finset.sum_filter_add_sum_filter_not]

/-- Pair-weight deficit $D(s, t) := \left(n - \frac{1}{2}\right) s - \frac{s^2}{2} - t$ measuring
the collision-weight loss $N - \left(\binom{n - s}{2} + t\right)$ of a permutation moving
$s = n - f$ vertices with $t$ two-cycles. -/
noncomputable def defectLoss (n s t : ℕ) : ℝ :=
  ((n : ℝ) - 1 / 2) * (s : ℝ) - (s : ℝ) ^ 2 / 2 - (t : ℝ)

theorem defectLoss_def (n s t : ℕ) :
    defectLoss n s t = ((n : ℝ) - 1 / 2) * (s : ℝ) - (s : ℝ) ^ 2 / 2 - (t : ℝ) := by rfl

@[simp, grind =]
theorem defectLoss_zero_zero (n : ℕ) : defectLoss n 0 0 = 0 := by
  rw [defectLoss_def]; norm_num

private lemma choose_two_cast_eq_all (k : ℕ) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]; ring

/-- Exact pair-weight decomposition $\binom{n - s}{2} + t = N - D(s, t)$ for all `s ≤ n` and
`t : ℕ`. -/
theorem choose_sub_add_cast_eq_edgeCount_sub_defectLoss {n s : ℕ} (hs : s ≤ n) (t : ℕ) :
    ((n - s).choose 2 + t : ℝ) = (edgeCount n : ℝ) - defectLoss n s t := by
  rw [edgeCount_def, defectLoss_def, choose_two_cast_eq_all, choose_two_cast_eq_all,
    Nat.cast_sub hs]
  ring

/-- For any defect profile `ft` with `(ft j).1 ≤ n`, the cast weight `(treeDefectWeight ft j : ℝ)`
equals `(edgeCount n : ℝ) - defectLoss n (n - (ft j).1) (ft j).2`. -/
theorem treeDefectWeight_cast_eq_edgeCount_sub_defectLoss {d n : ℕ} {ft : Fin d → ℕ × ℕ}
    {j : Fin d} (hj : (ft j).1 ≤ n) :
    (treeDefectWeight ft j : ℝ) =
      (edgeCount n : ℝ) - defectLoss n (n - (ft j).1) (ft j).2 := by
  have h1 : ((ft j).1.choose 2 : ℝ) = ((n - (n - (ft j).1)).choose 2 : ℝ) := by
    rw [Nat.sub_sub_self hj]
  rw [treeDefectWeight_apply, Nat.cast_add, h1]
  exact choose_sub_add_cast_eq_edgeCount_sub_defectLoss (Nat.sub_le n (ft j).1) (ft j).2

end NearEndpointDefs

/-! ### 2. Interval Gap and Monotone Moved-Vertex Ordering -/

section DefectOrdering

/-- Strict interval gap between consecutive moved-vertex levels: whenever $3 y + 2 \le 2 n$,
$s < s' \le y$, and $2 t' \le s'$, we have $D(s, t) < D(s', t')$. -/
theorem defectLoss_lt_of_lt {n y s s' t t' : ℕ} (hy : 3 * y + 2 ≤ 2 * n) (hss' : s < s')
    (hs'y : s' ≤ y) (ht' : 2 * t' ≤ s') :
    defectLoss n s t < defectLoss n s' t' := by
  have hyR : 3 * (y : ℝ) + 2 ≤ 2 * (n : ℝ) := by exact_mod_cast hy
  have hss'R : (s : ℝ) + 1 ≤ (s' : ℝ) := by exact_mod_cast hss'
  have hs'yR : (s' : ℝ) ≤ (y : ℝ) := by exact_mod_cast hs'y
  have ht'R : 2 * (t' : ℝ) ≤ (s' : ℝ) := by exact_mod_cast ht'
  have htR : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hprod : 0 ≤ ((s' : ℝ) - (s : ℝ) - 1) * (2 * (n : ℝ) - 1 - (s' : ℝ) - (s : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  rw [defectLoss_def, defectLoss_def]
  linarith

/-- Strict pair-weight drop across moved-vertex levels: whenever $3 y + 2 \le 2 n$, $s < s' \le y$,
and $2 t' \le s'$, we have $\binom{n - s'}{2} + t' < \binom{n - s}{2} + t$. -/
theorem choose_sub_add_lt_of_lt {n y s s' t t' : ℕ} (hy : 3 * y + 2 ≤ 2 * n) (hss' : s < s')
    (hs'y : s' ≤ y) (ht' : 2 * t' ≤ s') :
    (n - s').choose 2 + t' < (n - s).choose 2 + t := by
  have hlt : defectLoss n s t < defectLoss n s' t' := defectLoss_lt_of_lt hy hss' hs'y ht'
  have hcast : (((n - s').choose 2 + t' : ℕ) : ℝ) < (((n - s).choose 2 + t : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add,
      choose_sub_add_cast_eq_edgeCount_sub_defectLoss (by omega) t',
      choose_sub_add_cast_eq_edgeCount_sub_defectLoss (by omega) t]
    linarith
  exact Nat.cast_lt.mp hcast

/-- Whenever $3 y(n) + 2 \le 2 n$, every near-endpoint defect profile `ft ∈ nearEndpointDefects d n`
has nondecreasing moved-vertex counts $s_j = n - f_j$. -/
theorem monotone_moved_of_mem_nearEndpointDefects {d n : ℕ}
    (hy : 3 * movedCutoffY n + 2 ≤ 2 * n) {ft : Fin d → ℕ × ℕ}
    (hft : ft ∈ nearEndpointDefects d n) :
    Monotone (fun j : Fin d ↦ n - (ft j).1) := by
  obtain ⟨hadm, hnear⟩ := mem_nearEndpointDefects_iff.mp hft
  obtain ⟨hle, hanti, -⟩ := mem_admissibleTreeDefects_iff.mp hadm
  intro i j hij; by_contra hlt; push Not at hlt
  have hfi := hle i; have hfj := hle j; have hni := hnear i
  have hdrop : (n - (n - (ft i).1)).choose 2 + (ft i).2 <
      (n - (n - (ft j).1)).choose 2 + (ft j).2 :=
    choose_sub_add_lt_of_lt hy hlt (by omega) (by omega)
  rw [Nat.sub_sub_self (by omega), Nat.sub_sub_self (by omega)] at hdrop
  have hge := hanti hij
  rw [treeDefectWeight_apply, treeDefectWeight_apply] at hge; omega

/-- Eventually $3 y(n) + 2 \le 2 n$ as $n \to \infty$. -/
theorem eventually_three_mul_movedCutoffY_add_two_le_two_mul :
    ∀ᶠ n in atTop, 3 * movedCutoffY n + 2 ≤ 2 * n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop 3] with n hn2 hlog3
  have hy_real : (movedCutoffY n : ℝ) ≤ (n : ℝ) / 3 :=
    (movedCutoffY_le_div_log hn2).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) hlog3)
  have h3y : 3 * movedCutoffY n ≤ n := by
    have hmul : (3 * movedCutoffY n : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hmul
  omega

end DefectOrdering

/-! ### 3. Endpoint Ratio Bound and Transposition Geometric Sum -/

section EndpointRatioBound

/-- Linear moved-vertex decay coefficient
$b_j(n, \rho) := \frac{(j + 1)(n - 1 / 2)}{\rho} - \log n - 4$ governing the near-endpoint ratio
bound against the all-identity term. -/
noncomputable def nearEndpointCoeff {d : ℕ} (n : ℕ) (ρ : ℝ) (j : Fin d) : ℝ :=
  ((j.val + 1 : ℕ) : ℝ) * ((n : ℝ) - 1 / 2) / ρ - Real.log (n : ℝ) - 4

theorem nearEndpointCoeff_def {d : ℕ} (n : ℕ) (ρ : ℝ) :
    nearEndpointCoeff (d := d) n ρ =
      fun j ↦ ((j.val + 1 : ℕ) : ℝ) * ((n : ℝ) - 1 / 2) / ρ - Real.log (n : ℝ) - 4 := by rfl

@[simp, grind =]
theorem nearEndpointCoeff_apply {d : ℕ} (n : ℕ) (ρ : ℝ) (j : Fin d) :
    nearEndpointCoeff n ρ j =
      ((j.val + 1 : ℕ) : ℝ) * ((n : ℝ) - 1 / 2) / ρ - Real.log (n : ℝ) - 4 := by rfl

/-- Finite set of monotone moved-vertex profiles $0 \le s_0 \le \cdots \le s_{d-1} \le y$. -/
def monotoneMovedProfiles (d y : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic y).filter Monotone

theorem monotoneMovedProfiles_def (d y : ℕ) :
    monotoneMovedProfiles d y =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic y).filter Monotone := by rfl

@[simp, grind =]
theorem mem_monotoneMovedProfiles_iff {d y : ℕ} {s : Fin d → ℕ} :
    s ∈ monotoneMovedProfiles d y ↔ (∀ j : Fin d, s j ≤ y) ∧ Monotone s := by
  simp [monotoneMovedProfiles_def, Fintype.mem_piFinset]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha0 := hf a (Finset.mem_cons_self a s)
    have hale := hfg a (Finset.mem_cons_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    exact mul_le_mul hale (ih hs0 fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi))
      (Finset.prod_nonneg hs0) (ha0.trans hale)

private lemma factorial_le_factorial_sub_mul_pow {n s : ℕ} (hs : s ≤ n) :
    n.factorial ≤ (n - s).factorial * n ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hfac : (n - k).factorial ≤ n * (n - (k + 1)).factorial := by
      rw [hsub, Nat.factorial_succ]; exact Nat.mul_le_mul_right _ (by omega)
    calc
      n.factorial ≤ (n - k).factorial * n ^ k := ih (by omega)
      _ ≤ (n * (n - (k + 1)).factorial) * n ^ k := Nat.mul_le_mul_right _ hfac
      _ = (n - (k + 1)).factorial * n ^ (k + 1) := by rw [pow_succ]; ring

/-- Falling-factorial exponential upper bound $\frac{n!}{(n - s)!} \le \exp(s \log n)$ for
$1 \le n$ and $s \le n$. -/
theorem factorial_div_factorial_sub_le_exp {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n) :
    (n.factorial : ℝ) / ((n - s).factorial : ℝ) ≤ Real.exp ((s : ℝ) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub_pos : (0 : ℝ) < ((n - s).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnat : (n.factorial : ℝ) ≤ ((n - s).factorial : ℝ) * (n : ℝ) ^ s := by
    exact_mod_cast factorial_le_factorial_sub_mul_pow hs
  calc
    (n.factorial : ℝ) / ((n - s).factorial : ℝ)
      ≤ (n : ℝ) ^ s := (div_le_iff₀ hsub_pos).mpr (by linarith)
    _ = (Real.exp (Real.log (n : ℝ))) ^ s := by rw [Real.exp_log hn_pos]
    _ = Real.exp ((s : ℝ) * Real.log (n : ℝ)) := (Real.exp_nat_mul _ s).symm

private lemma single_defect_factor_le {d n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {ft : Fin d → ℕ × ℕ} (j : Fin d) (hfj_le : (ft j).1 ≤ n)
    (hq : ((j.val + 1 : ℕ) : ℝ) * ((n - (ft j).1 : ℕ) : ℝ) ≤ 8 * ρ) :
    Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight ft j : ℝ) / ρ) /
        (((ft j).1.factorial : ℝ) * (2 : ℝ) ^ (ft j).2 * ((ft j).2.factorial : ℝ)) ≤
      (Real.exp (((j.val + 1 : ℕ) : ℝ) *
          (treeDefectWeight (fun _ : Fin d ↦ (n, 0)) j : ℝ) / ρ) /
        ((n.factorial : ℝ) * (2 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ))) *
      Real.exp (-(nearEndpointCoeff n ρ j * ((n - (ft j).1 : ℕ) : ℝ))) *
      (Real.exp (((j.val + 1 : ℕ) : ℝ) * ((ft j).2 : ℝ) / ρ) /
        ((2 : ℝ) ^ (ft j).2 * ((ft j).2.factorial : ℝ))) := by
  set s : ℕ := n - (ft j).1; set t : ℕ := (ft j).2
  let c : ℝ := ((j.val + 1 : ℕ) : ℝ)
  let A : ℝ := Real.exp (c * (edgeCount n : ℝ) / ρ) / (n.factorial : ℝ)
  let D : ℝ := (2 : ℝ) ^ t * (t.factorial : ℝ)
  have hn_fac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hA_nn : 0 ≤ A := div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)
  have hD_pos : 0 < D := by
    have : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t); positivity
  have hwt : (treeDefectWeight ft j : ℝ) = (edgeCount n : ℝ) - defectLoss n s t :=
    treeDefectWeight_cast_eq_edgeCount_sub_defectLoss hfj_le
  have hwt0 : (treeDefectWeight (fun _ : Fin d ↦ (n, 0)) j : ℝ) = (edgeCount n : ℝ) := by
    rw [treeDefectWeight_apply, add_zero, edgeCount_def]
  have hfac_bound :
      (n.factorial : ℝ) / (((ft j).1).factorial : ℝ) ≤ Real.exp ((s : ℝ) * Real.log (n : ℝ)) := by
    rw [(Nat.sub_sub_self hfj_le).symm]
    exact factorial_div_factorial_sub_le_exp hn (Nat.sub_le n (ft j).1)
  have hsq_bound : c * (s : ℝ) ^ 2 / (2 * ρ) ≤ 4 * (s : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg s)
    linarith [show (c * (s : ℝ)) * (s : ℝ) = c * (s : ℝ) ^ 2 by ring]
  have hexp_le :
      Real.exp ((s : ℝ) * Real.log (n : ℝ) - c * defectLoss n s t / ρ) ≤
        Real.exp (-(nearEndpointCoeff n ρ j * (s : ℝ)) + c * (t : ℝ) / ρ) := by
    apply Real.exp_le_exp.mpr
    have hρ_ne : ρ ≠ 0 := hρ.ne'
    rw [defectLoss_def, nearEndpointCoeff_apply]
    have hsplit :
        (s : ℝ) * Real.log (n : ℝ) -
            c * (((n : ℝ) - 1 / 2) * (s : ℝ) - (s : ℝ) ^ 2 / 2 - (t : ℝ)) / ρ =
          -((c * ((n : ℝ) - 1 / 2) / ρ - Real.log (n : ℝ) - 4) * (s : ℝ)) + c * (t : ℝ) / ρ +
            (c * (s : ℝ) ^ 2 / (2 * ρ) - 4 * (s : ℝ)) := by dsimp only [c]; field_simp; ring
    linarith
  have hrew1 :
      Real.exp (c * (treeDefectWeight ft j : ℝ) / ρ) / (((ft j).1.factorial : ℝ) * D) =
        A * (((n.factorial : ℝ) / (((ft j).1).factorial : ℝ)) *
          Real.exp (-(c * defectLoss n s t / ρ))) / D := by
    rw [hwt, mul_sub, sub_div, sub_eq_add_neg, Real.exp_add]; dsimp only [A]
    calc
      (Real.exp (c * (edgeCount n : ℝ) / ρ) * Real.exp (-(c * defectLoss n s t / ρ))) /
          (((ft j).1.factorial : ℝ) * D)
        = (((Real.exp (c * (edgeCount n : ℝ) / ρ) / (n.factorial : ℝ)) * (n.factorial : ℝ)) /
            (((ft j).1).factorial : ℝ) * Real.exp (-(c * defectLoss n s t / ρ))) / D := by
          rw [div_mul_cancel₀ _ hn_fac_ne]; ring
      _ = (Real.exp (c * (edgeCount n : ℝ) / ρ) / (n.factorial : ℝ)) *
            (((n.factorial : ℝ) / (((ft j).1).factorial : ℝ)) *
              Real.exp (-(c * defectLoss n s t / ρ))) / D := by ring
  calc
    Real.exp (c * (treeDefectWeight ft j : ℝ) / ρ) /
        (((ft j).1.factorial : ℝ) * (2 : ℝ) ^ t * (t.factorial : ℝ))
      = Real.exp (c * (treeDefectWeight ft j : ℝ) / ρ) / (((ft j).1.factorial : ℝ) * D) := by
        dsimp only [D]; rw [mul_assoc]
    _ = A * (((n.factorial : ℝ) / (((ft j).1).factorial : ℝ)) *
          Real.exp (-(c * defectLoss n s t / ρ))) / D := hrew1
    _ ≤ A * (Real.exp ((s : ℝ) * Real.log (n : ℝ)) *
          Real.exp (-(c * defectLoss n s t / ρ))) / D :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hfac_bound (Real.exp_nonneg _)) hA_nn) hD_pos.le
    _ = A * Real.exp ((s : ℝ) * Real.log (n : ℝ) - c * defectLoss n s t / ρ) / D := by
        rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ A * Real.exp (-(nearEndpointCoeff n ρ j * (s : ℝ)) + c * (t : ℝ) / ρ) / D :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hA_nn) hD_pos.le
    _ = (Real.exp (c * (treeDefectWeight (fun _ : Fin d ↦ (n, 0)) j : ℝ) / ρ) /
          ((n.factorial : ℝ) * (2 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ))) *
        Real.exp (-(nearEndpointCoeff n ρ j * (s : ℝ))) *
        (Real.exp (c * (t : ℝ) / ρ) / ((2 : ℝ) ^ t * (t.factorial : ℝ))) := by
        dsimp only [A, D]
        rw [hwt0, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, mul_one, Real.exp_add]; ring

/-- Pointwise comparison of `treeDefectTerm ρ ft` against the all-identity term
`treeDefectTerm ρ (fun _ : Fin d ↦ (n, 0))` for `ft ∈ nearEndpointDefects d n` whenever `1 ≤ n`,
`0 < ρ`, and `(j + 1) s_j ≤ 8 ρ` for every `j`. -/
theorem treeDefectTerm_le_of_mem_nearEndpointDefects {d n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ : 0 < ρ) {ft : Fin d → ℕ × ℕ} (hft : ft ∈ nearEndpointDefects d n)
    (hquad : ∀ j : Fin d, ((j.val + 1 : ℕ) : ℝ) * ((n - (ft j).1 : ℕ) : ℝ) ≤ 8 * ρ) :
    treeDefectTerm ρ ft ≤
      treeDefectTerm ρ (fun _ : Fin d ↦ (n, 0)) *
        Real.exp (-∑ j : Fin d, nearEndpointCoeff n ρ j * ((n - (ft j).1 : ℕ) : ℝ)) *
        ∏ j : Fin d,
          Real.exp (((j.val + 1 : ℕ) : ℝ) * ((ft j).2 : ℝ) / ρ) /
            ((2 : ℝ) ^ (ft j).2 * ((ft j).2.factorial : ℝ)) := by
  obtain ⟨hadm, -⟩ := mem_nearEndpointDefects_iff.mp hft
  obtain ⟨hle, -, -⟩ := mem_admissibleTreeDefects_iff.mp hadm
  rw [treeDefectTerm_def, treeDefectTerm_def]
  refine (prod_le_prod_of_nonneg Finset.univ (fun j _ ↦ ?_) fun j _ ↦
    single_defect_factor_le hn hρ j (by have := hle j; omega) (hquad j)).trans_eq ?_
  · have hf_pos : (0 : ℝ) < (((ft j).1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have ht_pos : (0 : ℝ) < (((ft j).2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]

private lemma sum_Iic_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.Iic n, r ^ k ≤ 1 / (1 - r) := by
  have hrange : Finset.Iic n = Finset.range (n + 1) := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_range]; omega
  rw [hrange]
  have htel : ∀ m : ℕ, (1 - r) * ∑ k ∈ Finset.range m, r ^ k = 1 - r ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [le_div_iff₀ (sub_pos.mpr hr1), mul_comm, htel (n + 1)]
  linarith [pow_nonneg hr0 (n + 1)]

/-- Finite transposition-count geometric bound: whenever $c \le \log(3 / 2)$,
$\sum_{t = 0}^n \frac{\exp(c t)}{2^t t!} \le 4$. -/
theorem sum_Iic_exp_div_two_pow_factorial_le_four {c : ℝ} (hc : c ≤ Real.log (3 / 2))
    (n : ℕ) :
    ∑ t ∈ Finset.Iic n, Real.exp (c * (t : ℝ)) / ((2 : ℝ) ^ t * (t.factorial : ℝ)) ≤ 4 := by
  have hterm : ∀ t : ℕ,
      Real.exp (c * (t : ℝ)) / ((2 : ℝ) ^ t * (t.factorial : ℝ)) ≤ (3 / 4 : ℝ) ^ t := fun t ↦ by
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hfac1 : (1 : ℝ) ≤ (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
    have hexp : Real.exp (c * (t : ℝ)) ≤ (3 / 2 : ℝ) ^ t := by
      calc
        Real.exp (c * (t : ℝ)) ≤ Real.exp ((t : ℝ) * Real.log (3 / 2)) :=
          Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hc ht_nn])
        _ = (Real.exp (Real.log (3 / 2))) ^ t := Real.exp_nat_mul _ t
        _ = (3 / 2 : ℝ) ^ t := by rw [Real.exp_log (by norm_num)]
    calc
      Real.exp (c * (t : ℝ)) / ((2 : ℝ) ^ t * (t.factorial : ℝ))
        ≤ (3 / 2 : ℝ) ^ t / ((2 : ℝ) ^ t * (t.factorial : ℝ)) :=
          div_le_div_of_nonneg_right hexp (by positivity)
      _ ≤ (3 / 2 : ℝ) ^ t / ((2 : ℝ) ^ t * 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hfac1 (by positivity))
      _ = (3 / 4 : ℝ) ^ t := by rw [mul_one, ← div_pow]; norm_num
  calc
    ∑ t ∈ Finset.Iic n, Real.exp (c * (t : ℝ)) / ((2 : ℝ) ^ t * (t.factorial : ℝ))
      ≤ ∑ t ∈ Finset.Iic n, (3 / 4 : ℝ) ^ t := Finset.sum_le_sum fun t _ ↦ hterm t
    _ ≤ 1 / (1 - (3 / 4 : ℝ)) := sum_Iic_pow_le (by norm_num) (by norm_num) n
    _ = 4 := by norm_num

private lemma sum_comp_le_sum_of_injOn {α β : Type*} (A : Finset α) (B : Finset β)
    (φ : α → β) (g : β → ℝ) (hmaps : Set.MapsTo φ A B) (hinj : Set.InjOn φ A)
    (hg : ∀ y ∈ B, 0 ≤ g y) :
    ∑ x ∈ A, g (φ x) ≤ ∑ y ∈ B, g y := by
  classical
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
    fun y hy _ ↦ hg y hy

/-- Upper bound reducing `∑ ft ∈ nearEndpointDefects d n, treeDefectTerm ρ ft` to the monotone
moved-vertex exponential sum times $4^d \, T_\star$ whenever $3 y(n) + 2 \le 2 n$, $\rho > 0$,
$(j + 1) y(n) \le 8 \rho$, and $(j + 1) / \rho \le \log(3 / 2)$ for all `j : Fin d`. -/
theorem nearEndpoint_treeDefectSum_le {d n : ℕ} (hy : 3 * movedCutoffY n + 2 ≤ 2 * n)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hquad : ∀ j : Fin d, ((j.val + 1 : ℕ) : ℝ) * (movedCutoffY n : ℝ) ≤ 8 * ρ)
    (htrans : ∀ j : Fin d, ((j.val + 1 : ℕ) : ℝ) / ρ ≤ Real.log (3 / 2)) :
    ∑ ft ∈ nearEndpointDefects d n, treeDefectTerm ρ ft ≤
      (4 : ℝ) ^ d * treeDefectTerm ρ (fun _ : Fin d ↦ (n, 0)) *
        ∑ s ∈ monotoneMovedProfiles d (movedCutoffY n),
          Real.exp (-∑ j : Fin d, nearEndpointCoeff n ρ j * (s j : ℝ)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let T0 : ℝ := treeDefectTerm ρ (fun _ : Fin d ↦ (n, 0))
  let E : (Fin d → ℕ) → ℝ := fun s ↦
    Real.exp (-∑ j : Fin d, nearEndpointCoeff n ρ j * (s j : ℝ))
  let sOf : (Fin d → ℕ × ℕ) → Fin d → ℕ := fun ft j ↦ n - (ft j).1
  have hmaps_s : Set.MapsTo sOf (nearEndpointDefects d n)
      (monotoneMovedProfiles d (movedCutoffY n)) := by
    intro ft hft
    have hft' : ft ∈ nearEndpointDefects d n := Finset.mem_coe.mp hft
    obtain ⟨-, hnear⟩ := mem_nearEndpointDefects_iff.mp hft'
    rw [Finset.mem_coe, mem_monotoneMovedProfiles_iff]
    refine ⟨fun j ↦ ?_, monotone_moved_of_mem_nearEndpointDefects hy hft'⟩
    have hj := hnear j
    dsimp only [sOf]; omega
  let tTerm : Fin d → ℕ → ℝ := fun j k ↦
    Real.exp (((j.val + 1 : ℕ) : ℝ) * (k : ℝ) / ρ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))
  have htTerm_nn : ∀ (j : Fin d) (k : ℕ), 0 ≤ tTerm j k := fun j k ↦ by
    have : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  have hprod_t_le :
      (∑ t ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Iic n), ∏ j : Fin d, tTerm j (t j)) ≤
        (4 : ℝ) ^ d := by
    rw [Finset.sum_prod_piFinset]
    calc
      ∏ j : Fin d, ∑ k ∈ Finset.Iic n, tTerm j k
        ≤ ∏ _j : Fin d, (4 : ℝ) := by
          refine prod_le_prod_of_nonneg Finset.univ
            (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ htTerm_nn j k) fun j _ ↦ ?_
          have heq : ∀ k : ℕ, tTerm j k =
              Real.exp ((((j.val + 1 : ℕ) : ℝ) / ρ) * (k : ℝ)) /
                ((2 : ℝ) ^ k * (k.factorial : ℝ)) := fun k ↦ by
            dsimp only [tTerm]; rw [div_mul_eq_mul_div]
          simp_rw [heq]
          exact sum_Iic_exp_div_two_pow_factorial_le_four (htrans j) n
      _ = (4 : ℝ) ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfiber : ∀ s ∈ monotoneMovedProfiles d (movedCutoffY n),
      ∑ ft ∈ (nearEndpointDefects d n).filter (fun ft ↦ sOf ft = s), treeDefectTerm ρ ft ≤
        (4 : ℝ) ^ d * T0 * E s := by
    intro s _
    let Fib := (nearEndpointDefects d n).filter (fun ft ↦ sOf ft = s)
    let sndOf : (Fin d → ℕ × ℕ) → Fin d → ℕ := fun ft j ↦ (ft j).2
    let TBox := Fintype.piFinset (fun _ : Fin d ↦ Finset.Iic n)
    have hpt : ∀ ft ∈ Fib,
        treeDefectTerm ρ ft ≤ T0 * E s * ∏ j : Fin d, tTerm j (sndOf ft j) := by
      intro ft hft
      obtain ⟨hft_near, hs_eq⟩ := Finset.mem_filter.mp hft
      have hnear_j := (mem_nearEndpointDefects_iff.mp hft_near).2
      have hquad_ft :
          ∀ j : Fin d, ((j.val + 1 : ℕ) : ℝ) * ((n - (ft j).1 : ℕ) : ℝ) ≤ 8 * ρ := fun j ↦ by
        have hsy : n - (ft j).1 ≤ movedCutoffY n := by have := hnear_j j; omega
        have hsyR : ((n - (ft j).1 : ℕ) : ℝ) ≤ (movedCutoffY n : ℝ) := by exact_mod_cast hsy
        exact (mul_le_mul_of_nonneg_left hsyR (Nat.cast_nonneg _)).trans (hquad j)
      have hle := treeDefectTerm_le_of_mem_nearEndpointDefects hn1 hρ hft_near hquad_ft
      have hs_fun : ∀ j : Fin d, n - (ft j).1 = s j := congr_fun hs_eq
      dsimp only [T0, E, tTerm, sndOf]
      simpa only [hs_fun] using hle
    have hmaps_t : Set.MapsTo sndOf Fib TBox := by
      intro ft hft
      obtain ⟨hft_near, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hft)
      have hle := (mem_admissibleTreeDefects_iff.mp (mem_nearEndpointDefects_iff.mp hft_near).1).1
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j; have hj := hle j; rw [Finset.mem_Iic]; dsimp only [sndOf]; omega
    have hinj_t : Set.InjOn sndOf Fib := by
      intro ft₁ h₁ ft₂ h₂ heq
      obtain ⟨hnear₁, hs₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
      obtain ⟨hnear₂, hs₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
      have hle₁ := (mem_admissibleTreeDefects_iff.mp (mem_nearEndpointDefects_iff.mp hnear₁).1).1
      have hle₂ := (mem_admissibleTreeDefects_iff.mp (mem_nearEndpointDefects_iff.mp hnear₂).1).1
      funext j; refine Prod.ext ?_ (congr_fun heq j)
      have hs₁j := congr_fun hs₁ j; have hs₂j := congr_fun hs₂ j
      have hf₁ := hle₁ j; have hf₂ := hle₂ j; dsimp only [sOf] at hs₁j hs₂j; omega
    have hsum_t : (∑ ft ∈ Fib, ∏ j : Fin d, tTerm j (sndOf ft j)) ≤ (4 : ℝ) ^ d :=
      (sum_comp_le_sum_of_injOn Fib TBox sndOf (fun t ↦ ∏ j : Fin d, tTerm j (t j))
        hmaps_t hinj_t (fun t _ ↦ Finset.prod_nonneg fun j _ ↦ htTerm_nn j (t j))).trans hprod_t_le
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum_t
      (mul_nonneg (treeDefectTerm_nonneg _ _) (Real.exp_nonneg _))).trans_eq (by ring)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_s]
  exact (Finset.sum_le_sum hfiber).trans_eq (Finset.mul_sum _ _ _).symm

end EndpointRatioBound

/-! ### 4. Difference Coordinates $u_a$ and Positive Suffix Sums -/

section DifferenceCoordinates

/-- Nonnegative difference coordinates $u_0 = s_0$ and $u_a = s_a - s_{a-1}$ ($a \ge 1$) of a
moved-vertex profile `s : Fin d → ℕ`. -/
def movedDiff {d : ℕ} (s : Fin d → ℕ) (a : Fin d) : ℕ :=
  if a.val = 0 then s a else s a - s ⟨a.val - 1, by omega⟩

theorem movedDiff_def {d : ℕ} (s : Fin d → ℕ) :
    movedDiff s = fun a ↦ if a.val = 0 then s a else s a - s ⟨a.val - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem movedDiff_apply {d : ℕ} (s : Fin d → ℕ) (a : Fin d) :
    movedDiff s a = if a.val = 0 then s a else s a - s ⟨a.val - 1, by omega⟩ := by rfl

/-- Prefix-sum inversion $s_j = \sum_{a \le j} u_a$ for every monotone profile `s : Fin d → ℕ`. -/
theorem sum_movedDiff_le_eq {d : ℕ} {s : Fin d → ℕ} (hs : Monotone s) (j : Fin d) :
    ∑ a ∈ Finset.univ.filter (· ≤ j), movedDiff s a = s j := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero =>
    have hsing : Finset.univ.filter (· ≤ (⟨0, hk⟩ : Fin d)) = {⟨0, hk⟩} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    rw [hsing, Finset.sum_singleton, movedDiff_apply]; simp
  | succ k ih =>
    have hins :
        Finset.univ.filter (· ≤ (⟨k + 1, hk⟩ : Fin d)) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter (· ≤ (⟨k, by omega⟩ : Fin d))) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    have hnot : (⟨k + 1, hk⟩ : Fin d) ∉ Finset.univ.filter (· ≤ (⟨k, by omega⟩ : Fin d)) := by
      simp [Fin.le_iff_val_le_val]
    rw [hins, Finset.sum_insert hnot, ih (by omega), movedDiff_apply]
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_tsub_cancel_right]
    have hle : s ⟨k, by omega⟩ ≤ s ⟨k + 1, hk⟩ := hs (Fin.le_iff_val_le_val.mpr (Nat.le_succ k))
    omega

/-- `movedDiff` is injective on `monotoneMovedProfiles d y`. -/
theorem movedDiff_injOn_monotoneMovedProfiles (d y : ℕ) :
    Set.InjOn movedDiff (monotoneMovedProfiles d y : Set (Fin d → ℕ)) := by
  intro s₁ hs₁ s₂ hs₂ heq
  have hm₁ : Monotone s₁ := (mem_monotoneMovedProfiles_iff.mp (Finset.mem_coe.mp hs₁)).2
  have hm₂ : Monotone s₂ := (mem_monotoneMovedProfiles_iff.mp (Finset.mem_coe.mp hs₂)).2
  funext j
  rw [← sum_movedDiff_le_eq hm₁ j, ← sum_movedDiff_le_eq hm₂ j, heq]

/-- Summation by parts $\sum_{j=0}^{d-1} b_j s_j = \sum_{a=0}^{d-1} u_a \sum_{j \ge a} b_j$ for any
monotone profile `s : Fin d → ℕ` and weights `b : Fin d → ℝ`. -/
theorem sum_mul_eq_sum_movedDiff_mul_suffix {d : ℕ} (b : Fin d → ℝ) {s : Fin d → ℕ}
    (hs : Monotone s) :
    ∑ j : Fin d, b j * (s j : ℝ) =
      ∑ a : Fin d, (movedDiff s a : ℝ) * ∑ j ∈ Finset.univ.filter (a ≤ ·), b j := by
  have hs_eq : ∀ j : Fin d,
      b j * (s j : ℝ) = ∑ a ∈ Finset.univ.filter (· ≤ j), b j * (movedDiff s a : ℝ) := fun j ↦ by
    rw [← sum_movedDiff_le_eq hs j, Nat.cast_sum, Finset.mul_sum]
  simp_rw [hs_eq, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · ring
  · exact (mul_zero _).symm

/-- Whenever every suffix sum $\sum_{j \ge a} b_j$ is at least $\log 2$, the monotone moved-vertex
exponential sum $\sum_{0 \le s_0 \le \cdots \le s_{d-1} \le y} \exp\left(-\sum_j b_j s_j\right)$ is
bounded above by $2^d$. -/
theorem sum_monotoneMovedProfiles_exp_le {d : ℕ} (y : ℕ) {b : Fin d → ℝ}
    (hb : ∀ a : Fin d, Real.log 2 ≤ ∑ j ∈ Finset.univ.filter (a ≤ ·), b j) :
    ∑ s ∈ monotoneMovedProfiles d y, Real.exp (-∑ j : Fin d, b j * (s j : ℝ)) ≤ (2 : ℝ) ^ d := by
  let S : Fin d → ℝ := fun a ↦ ∑ j ∈ Finset.univ.filter (a ≤ ·), b j
  let UBox : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d ↦ Finset.Iic y)
  have hrew : ∀ s ∈ monotoneMovedProfiles d y,
      Real.exp (-∑ j : Fin d, b j * (s j : ℝ)) =
        ∏ a : Fin d, Real.exp (-((movedDiff s a : ℝ) * S a)) := fun s hs ↦ by
    rw [sum_mul_eq_sum_movedDiff_mul_suffix b (mem_monotoneMovedProfiles_iff.mp hs).2,
      ← Finset.sum_neg_distrib, Real.exp_sum]
  have hmaps_u : Set.MapsTo movedDiff
      (monotoneMovedProfiles d y : Set (Fin d → ℕ)) (UBox : Set (Fin d → ℕ)) := by
    intro s hs
    have hle := (mem_monotoneMovedProfiles_iff.mp (Finset.mem_coe.mp hs)).1
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro a; rw [Finset.mem_Iic, movedDiff_apply]; have ha := hle a; split_ifs <;> omega
  calc
    ∑ s ∈ monotoneMovedProfiles d y, Real.exp (-∑ j : Fin d, b j * (s j : ℝ))
      = ∑ s ∈ monotoneMovedProfiles d y,
          ∏ a : Fin d, Real.exp (-((movedDiff s a : ℝ) * S a)) := Finset.sum_congr rfl hrew
    _ ≤ ∑ u ∈ UBox, ∏ a : Fin d, Real.exp (-((u a : ℝ) * S a)) :=
        sum_comp_le_sum_of_injOn (monotoneMovedProfiles d y) UBox movedDiff
          (fun u ↦ ∏ a : Fin d, Real.exp (-((u a : ℝ) * S a))) hmaps_u
          (movedDiff_injOn_monotoneMovedProfiles d y)
          (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
    _ = ∏ a : Fin d, ∑ k ∈ Finset.Iic y, Real.exp (-((k : ℝ) * S a)) :=
        Finset.sum_prod_piFinset (Finset.Iic y) (fun a k ↦ Real.exp (-((k : ℝ) * S a)))
    _ ≤ ∏ _a : Fin d, (2 : ℝ) := by
        refine prod_le_prod_of_nonneg Finset.univ
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) fun a _ ↦ ?_
        have hterm : ∀ k : ℕ, Real.exp (-((k : ℝ) * S a)) ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
          calc
            Real.exp (-((k : ℝ) * S a)) ≤ Real.exp ((k : ℝ) * Real.log (1 / 2 : ℝ)) := by
              apply Real.exp_le_exp.mpr; rw [hlog_half]
              linarith [mul_le_mul_of_nonneg_left (hb a) hk_nn]
            _ = (Real.exp (Real.log (1 / 2 : ℝ))) ^ k := Real.exp_nat_mul _ k
            _ = (1 / 2 : ℝ) ^ k := by rw [Real.exp_log (by norm_num)]
        exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans
          ((sum_Iic_pow_le (by norm_num) (by norm_num) y).trans_eq (by norm_num))
    _ = (2 : ℝ) ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_ge_fin {d : ℕ} (a : Fin d) :
    (Finset.univ.filter (a ≤ ·)).card = d - a.val := by
  have himg : (Finset.univ.filter (a ≤ ·)).image Fin.val = Finset.Ico a.val d := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.le_iff_val_le_val, Finset.mem_Ico]
    exact ⟨fun ⟨j, hj, hjk⟩ ↦ ⟨hjk ▸ hj, hjk ▸ j.isLt⟩,
      fun ⟨hak, hkd⟩ ↦ ⟨⟨k, hkd⟩, hak, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

private lemma two_mul_sum_range_add_one (k : ℕ) :
    2 * ∑ i ∈ Finset.range k, (i + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma sub_mul_add_eq (d x : ℕ) (hx : x ≤ d) :
    (d - x) * (d + x + 1) + x * (x + 1) = d * (d + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [Nat.add_sub_cancel_left]; ring

private lemma two_mul_sum_filter_ge_val_add_one {d : ℕ} (a : Fin d) :
    2 * ∑ j ∈ Finset.univ.filter (a ≤ ·), (j.val + 1) = (d - a.val) * (d + a.val + 1) := by
  have htot : 2 * ∑ j : Fin d, (j.val + 1) = d * (d + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) d]
    exact two_mul_sum_range_add_one d
  have hlt : 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ a ≤ j), (j.val + 1) =
      a.val * (a.val + 1) := by
    have himg :
        (Finset.univ.filter (fun j : Fin d ↦ ¬ a ≤ j)).image Fin.val = Finset.range a.val := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_iff_val_le_val, not_le, Finset.mem_range]
      exact ⟨fun ⟨j, hj, hjk⟩ ↦ hjk ▸ hj, fun hka ↦ ⟨⟨k, hka.trans a.isLt⟩, hka, rfl⟩⟩
    have hsum_img :
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ a ≤ j), (j.val + 1) =
          ∑ i ∈ Finset.range a.val, (i + 1) := by
      rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ Fin.val_injective h]
    rw [hsum_img, two_mul_sum_range_add_one]
  have hpart := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin d)) (a ≤ ·) (fun j : Fin d ↦ j.val + 1)
  linarith [sub_mul_add_eq d a.val a.isLt.le]

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Suffix-sum asymptotic: for $m \ge 2$, $\omega(n) \to \infty$, and every `a : Fin (m - 1)`
(writing $a' = a + 1 \in \{1, \dots, m - 1\}$),
$\frac{1}{\log n} \sum_{j \ge a} b_j(n, \rho_0(n)) \to \frac{(m - a')(m + 2 a' - 2)}{m}$. -/
theorem tendsto_suffixSum_nearEndpointCoeff_div_log {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) (a : Fin (m - 1)) :
    Tendsto
      (fun n ↦
        (∑ j ∈ Finset.univ.filter (a ≤ ·),
            nearEndpointCoeff n (rhoEndpoint m n ω) j) / Real.log (n : ℝ))
      atTop
      (𝓝 (((m - (a.val + 1)) * (m + 2 * (a.val + 1) - 2) : ℝ) / (m : ℝ))) := by
  have hm1 : 1 ≤ m := by omega
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun n : ℕ ↦ 4 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hinv_rho_log :
      Tendsto (fun n : ℕ ↦ 1 / (2 * rhoEndpoint m n ω * Real.log (n : ℝ))) atTop (𝓝 0) := by
    have hprod :
        Tendsto (fun n : ℕ ↦
          ((1 / 2 : ℝ) * ((1 : ℝ) / rhoEndpoint m n ω)) * ((1 : ℝ) / Real.log (n : ℝ)))
          atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_rhoEndpoint_atTop hm1 hω))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_top)
    exact hprod.congr fun n ↦ by ring
  have hterm : ∀ j : Fin (m - 1),
      Tendsto (fun n ↦ nearEndpointCoeff n (rhoEndpoint m n ω) j / Real.log (n : ℝ)) atTop
        (𝓝 (((j.val + 1 : ℕ) : ℝ) * (4 / (m : ℝ)) - 1)) := fun j ↦ by
    have hcomb :
        Tendsto (fun n : ℕ ↦
          ((j.val + 1 : ℕ) : ℝ) * ((n : ℝ) / (rhoEndpoint m n ω * Real.log (n : ℝ))) -
            ((j.val + 1 : ℕ) : ℝ) * (1 / (2 * rhoEndpoint m n ω * Real.log (n : ℝ))) -
            1 - 4 / Real.log (n : ℝ))
          atTop (𝓝 (((j.val + 1 : ℕ) : ℝ) * (4 / (m : ℝ)) - 1)) := by
      have h1 := (tendsto_const_nhds (x := ((j.val + 1 : ℕ) : ℝ))).mul
        (tendsto_natCast_div_rhoEndpoint_mul_log hm1 hω)
      have h2 := (tendsto_const_nhds (x := ((j.val + 1 : ℕ) : ℝ))).mul hinv_rho_log
      simpa using ((h1.sub h2).sub tendsto_const_nhds).sub hinv_log
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 3, eventually_rhoEndpoint_pos m hω] with n hn3 hρ
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hρ_ne : rhoEndpoint m n ω ≠ 0 := hρ.ne'
    rw [nearEndpointCoeff_apply]; field_simp
  have hsum := tendsto_sum_finset (Finset.univ.filter (a ≤ ·)) fun j _ ↦ hterm j
  have hval :
      (∑ j ∈ Finset.univ.filter (a ≤ ·), (((j.val + 1 : ℕ) : ℝ) * (4 / (m : ℝ)) - 1)) =
        ((m - (a.val + 1)) * (m + 2 * (a.val + 1) - 2) : ℝ) / (m : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, card_filter_ge_fin,
      nsmul_eq_mul, mul_one]
    have h2sum :
        2 * (∑ j ∈ Finset.univ.filter (a ≤ ·), ((j.val + 1 : ℕ) : ℝ)) =
          ((m - 1 - a.val : ℕ) : ℝ) * ((m - 1 + a.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_sum_filter_ge_val_add_one a
    have ha_lt : a.val < m - 1 := a.isLt
    have hc1 : ((m - 1 - a.val : ℕ) : ℝ) = (m : ℝ) - ((a.val : ℝ) + 1) := by
      rw [show m - 1 - a.val = m - (a.val + 1) by omega, Nat.cast_sub (by omega), Nat.cast_add,
        Nat.cast_one]
    have hc2 : ((m - 1 + a.val + 1 : ℕ) : ℝ) = (m : ℝ) + (a.val : ℝ) := by
      rw [show m - 1 + a.val + 1 = m + a.val by omega, Nat.cast_add]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hc1, hc2] at h2sum; rw [hc1]; field_simp; linarith
  rw [hval] at hsum
  exact hsum.congr fun _ ↦ (Finset.sum_div _ _ _).symm

/-- Uniform eventual positivity of all near-endpoint suffix sums: for $m \ge 2$ and
$\omega(n) \to \infty$, eventually $\sum_{j \ge a} b_j(n, \rho_0(n)) \ge \log 2$ holds
simultaneously for all `a : Fin (m - 1)`. -/
theorem eventually_log_two_le_suffixSum_nearEndpointCoeff {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    ∀ᶠ n in atTop, ∀ a : Fin (m - 1),
      Real.log 2 ≤
        ∑ j ∈ Finset.univ.filter (a ≤ ·), nearEndpointCoeff n (rhoEndpoint m n ω) j := by
  rw [eventually_all]
  intro a
  have ha_le : (a.val : ℝ) + 2 ≤ (m : ℝ) := by
    have : a.val + 2 ≤ m := by have := a.isLt; omega
    exact_mod_cast this
  have ha_nn : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg a.val
  have hlim_ge_one :
      (1 : ℝ) ≤ ((m - (a.val + 1)) * (m + 2 * (a.val + 1) - 2) : ℝ) / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [one_le_div hm_pos]
    have hnonneg : 0 ≤ ((m : ℝ) - ((a.val : ℝ) + 2)) * ((m : ℝ) + 2 * (a.val : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    have hid :
        ((m - (a.val + 1)) * (m + 2 * (a.val + 1) - 2) : ℝ) =
          (m : ℝ) + ((m : ℝ) - ((a.val : ℝ) + 2)) * ((m : ℝ) + 2 * (a.val : ℝ)) +
            2 * (a.val : ℝ) := by ring
    linarith
  have hgt_half :
      (1 / 2 : ℝ) < ((m - (a.val + 1)) * (m + 2 * (a.val + 1) - 2) : ℝ) / (m : ℝ) := by linarith
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [
      (tendsto_suffixSum_nearEndpointCoeff_div_log hm hω a).eventually (lt_mem_nhds hgt_half),
      hlog_top.eventually_ge_atTop (2 * Real.log 2),
      eventually_ge_atTop 3] with n hquo hlog2 hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  linarith [(le_div_iff₀ hlog_pos).mp hquo.le]

end DifferenceCoordinates

/-! ### 5. Near-Endpoint Asymptotic Vanishing and `[Nontrivial]` Witnesses -/

section NearEndpointVanishing

/-- **Near-Endpoint Tree-Sum Vanishing**: for $m \ge 2$ and $\omega(n) \to \infty$, the sum of
`treeDefectTerm (rhoEndpoint m n ω) ft` over `nearEndpointDefects (m - 1) n` converges to $0$ as
$n \to \infty$. -/
theorem tendsto_nearEndpoint_treeDefectSum_zero {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n ↦ ∑ ft ∈ nearEndpointDefects (m - 1) n, treeDefectTerm (rhoEndpoint m n ω) ft)
      atTop (𝓝 0) := by
  have hm1 : 1 ≤ m := by omega
  have hmaj :
      Tendsto (fun n : ℕ ↦
        (8 : ℝ) ^ (m - 1) *
          Real.exp ((m.choose 2 : ℝ) * (edgeCount n : ℝ) / rhoEndpoint m n ω -
            ((m - 1 : ℕ) : ℝ) * logFact n))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (8 : ℝ) ^ (m - 1))).mul (tendsto_exp_all_diagonal_zero hm hω)
  have hlt8 : (4 : ℝ) / (m : ℝ) < 8 / (m : ℝ) :=
    div_lt_div_of_pos_right (by norm_num) (Nat.cast_pos.mpr hm1)
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
  · exact Eventually.of_forall fun n ↦ Finset.sum_nonneg fun ft _ ↦ treeDefectTerm_nonneg _ ft
  · filter_upwards [
        eventually_ge_atTop 3,
        eventually_three_mul_movedCutoffY_add_two_le_two_mul,
        eventually_rhoEndpoint_pos m hω,
        (tendsto_natCast_div_rhoEndpoint_mul_log hm1 hω).eventually (gt_mem_nhds hlt8),
        (tendsto_rhoEndpoint_atTop hm1 hω).eventually_ge_atTop
          ((m : ℝ) / Real.log (3 / 2 : ℝ)),
        eventually_log_two_le_suffixSum_nearEndpointCoeff hm hω
      ] with n hn3 hy hρ hquo8 hρ_big hsuffix
    have hquad : ∀ j : Fin (m - 1),
        ((j.val + 1 : ℕ) : ℝ) * (movedCutoffY n : ℝ) ≤ 8 * rhoEndpoint m n ω := fun j ↦ by
      have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j.val + 1 ≤ m)
      have hy_div : (movedCutoffY n : ℝ) / rhoEndpoint m n ω ≤ 8 / (m : ℝ) :=
        (div_le_div_of_nonneg_right (movedCutoffY_le_div_log (by omega)) hρ.le).trans
          ((by rw [div_div, mul_comm] : ((n : ℝ) / Real.log (n : ℝ)) / rhoEndpoint m n ω =
            (n : ℝ) / (rhoEndpoint m n ω * Real.log (n : ℝ))).trans_le hquo8.le)
      have hy_mul : (movedCutoffY n : ℝ) ≤ (8 / (m : ℝ)) * rhoEndpoint m n ω :=
        (div_le_iff₀ hρ).mp hy_div
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_le_mul hj_le hy_mul (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq
        (by rw [← mul_assoc, mul_div_cancel₀ _ hm_ne])
    have htrans : ∀ j : Fin (m - 1),
        ((j.val + 1 : ℕ) : ℝ) / rhoEndpoint m n ω ≤ Real.log (3 / 2 : ℝ) := fun j ↦ by
      have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j.val + 1 ≤ m)
      rw [div_le_iff₀ hρ]
      linarith [(div_le_iff₀ hlog32_pos).mp hρ_big]
    have hstep1 := nearEndpoint_treeDefectSum_le hy hρ hquad htrans
    have hstep2 := sum_monotoneMovedProfiles_exp_le (movedCutoffY n) hsuffix
    have hpow : (4 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (m - 1) = (8 : ℝ) ^ (m - 1) := by
      rw [← mul_pow]; norm_num
    refine hstep1.trans ((mul_le_mul_of_nonneg_left hstep2
      (mul_nonneg (by positivity) (treeDefectTerm_nonneg _ _))).trans_eq ?_)
    rw [treeDefectTerm_const_allFixed hm1 n (rhoEndpoint m n ω)]
    linear_combination
      Real.exp ((m.choose 2 : ℝ) * (edgeCount n : ℝ) / rhoEndpoint m n ω -
        ((m - 1 : ℕ) : ℝ) * logFact n) * hpow

/-- Filter-inlined form of `tendsto_nearEndpoint_treeDefectSum_zero` directly on
`(admissibleTreeDefects (m - 1) n).filter (fun ft ↦ ∀ j, n - movedCutoffY n ≤ (ft j).1)`. -/
theorem tendsto_filter_admissibleTreeDefects_nearEndpoint_zero {m : ℕ} (hm : 2 ≤ m)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n ↦
        ∑ ft ∈ (admissibleTreeDefects (m - 1) n).filter
            (fun ft ↦ ∀ j : Fin (m - 1), n - movedCutoffY n ≤ (ft j).1),
          treeDefectTerm (rhoEndpoint m n ω) ft)
      atTop (𝓝 0) := by
  simp_rw [← nearEndpointDefects_def]
  exact tendsto_nearEndpoint_treeDefectSum_zero hm hω

/-- Overcount-multiplied near-endpoint vanishing: for $m \ge 2$ and $\omega(n) \to \infty$,
`treeOvercountConst m` times the near-endpoint tree defect sum converges to $0$. -/
theorem tendsto_mul_nearEndpoint_treeDefectSum_zero {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n ↦ (treeOvercountConst m : ℝ) *
        ∑ ft ∈ nearEndpointDefects (m - 1) n, treeDefectTerm (rhoEndpoint m n ω) ft)
      atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := (treeOvercountConst m : ℝ))).mul
      (tendsto_nearEndpoint_treeDefectSum_zero hm hω)

/-- Filter-inlined overcount-multiplied near-endpoint vanishing on `admissibleTreeDefects`. -/
theorem tendsto_mul_filter_admissibleTreeDefects_nearEndpoint_zero {m : ℕ} (hm : 2 ≤ m)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto
      (fun n ↦ (treeOvercountConst m : ℝ) *
        ∑ ft ∈ (admissibleTreeDefects (m - 1) n).filter
            (fun ft ↦ ∀ j : Fin (m - 1), n - movedCutoffY n ≤ (ft j).1),
          treeDefectTerm (rhoEndpoint m n ω) ft)
      atTop (𝓝 0) := by
  simp_rw [← nearEndpointDefects_def]
  exact tendsto_mul_nearEndpoint_treeDefectSum_zero hm hω

private lemma smallWeightK0_four_le_one : smallWeightK0 4 ≤ 1 := by
  have hlog4 : Real.log (4 : ℝ) < 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have hsq : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by
      linarith [mul_lt_mul h2 h2.le (by norm_num) hpos.le]
    rw [← Real.exp_add, one_add_one_eq_two] at hsq
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hsq
  have hx0 : smallWeightX0 4 ≤ 2 := by
    rw [smallWeightX0_def]; push_cast; exact Nat.ceil_le.mpr hlog4.le
  rw [smallWeightK0_def]
  exact (Nat.choose_le_choose 2 hx0).trans (by decide)

/-- Non-vacuity witness on the `[Nontrivial]` space `Fin 2 → ℕ × ℕ` ($m = 3$ layers, $n = 4$
vertices): the all-fixed profile `fun _ ↦ (4, 0)` belongs to `nearEndpointDefects 2 4`. -/
theorem exists_mem_nearEndpointDefects :
    ∃ ft : Fin 2 → ℕ × ℕ, ft ∈ nearEndpointDefects 2 4 := by
  refine ⟨fun _ ↦ (4, 0), ?_⟩
  rw [mem_nearEndpointDefects_iff, mem_admissibleTreeDefects_iff]
  refine ⟨⟨fun _ ↦ by norm_num, ?_, fun _ ↦ ?_⟩, fun _ ↦ Nat.sub_le 4 _⟩
  · intro _ _ _; rw [treeDefectWeight_apply, treeDefectWeight_apply]
  · have hK0 : smallWeightK0 4 ≤ 1 := smallWeightK0_four_le_one
    have hwt : treeDefectWeight (fun _ : Fin 2 ↦ (4, 0)) ⟨0, by omega⟩ = 6 := by
      rw [treeDefectWeight_apply]; rfl
    omega

/-- Active proper-subset witness on the `[Nontrivial]` space `Fin 2 → ℕ × ℕ`: the profile sending
`0 ↦ (4, 0)` and `1 ↦ (0, 0)` belongs to `admissibleTreeDefects 2 4` but not to
`nearEndpointDefects 2 4`. -/
theorem exists_mem_admissibleTreeDefects_notMem_nearEndpointDefects :
    ∃ ft : Fin 2 → ℕ × ℕ, ft ∈ admissibleTreeDefects 2 4 ∧ ft ∉ nearEndpointDefects 2 4 := by
  let ft : Fin 2 → ℕ × ℕ := fun j ↦ if j.val = 0 then (4, 0) else (0, 0)
  refine ⟨ft, ?_, ?_⟩
  · rw [mem_admissibleTreeDefects_iff]
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, fun _ ↦ ?_⟩
    · dsimp only [ft]; split_ifs <;> norm_num
    · rw [treeDefectWeight_apply, treeDefectWeight_apply]; dsimp only [ft]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · simp [hi, hj]
      · simp [hi, hj]
      · exact False.elim (hi (Nat.eq_zero_of_le_zero
          ((Fin.le_iff_val_le_val.mp hij).trans (Nat.le_zero.mpr hj))))
      · simp [hi, hj]
    · have hK0 : smallWeightK0 4 ≤ 1 := smallWeightK0_four_le_one
      have hwt : treeDefectWeight ft ⟨0, by omega⟩ = 6 := by rw [treeDefectWeight_apply]; rfl
      omega
  · rw [mem_nearEndpointDefects_iff]
    rintro ⟨-, hnear⟩
    have hlog4_gt : (1 : ℝ) < Real.log (4 : ℝ) := by
      have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
      have hpos : 0 < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
      have hsq : (1 / 4 : ℝ) < Real.exp (-1 : ℝ) := by
        have h := mul_lt_mul hhalf hhalf.le (by norm_num) hpos.le
        rw [← Real.exp_add] at h
        convert (show (1 / 4 : ℝ) < Real.exp (-1 / 2 + -1 / 2) by linarith) using 2; norm_num
      have hexp1 : Real.exp 1 < 4 := by
        have hprod : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
        linarith [mul_lt_mul_of_pos_right hsq (Real.exp_pos 1)]
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1
    have hy4 : movedCutoffY 4 ≤ 3 := by
      rw [movedCutoffY_def]; push_cast
      have hlt4 : ⌊(4 : ℝ) / Real.log (4 : ℝ)⌋₊ < 4 :=
        (Nat.floor_lt (by positivity)).mpr (div_lt_self (by norm_num) hlog4_gt)
      omega
    have hj1 := hnear ⟨1, by omega⟩
    have hft1 : (ft ⟨1, by omega⟩).1 = 0 := rfl
    omega

/-- Non-tautology witness on the `[Nontrivial]` space `Fin 2 → ℕ × ℕ`: there exists a defect
profile outside `nearEndpointDefects 2 4`. -/
theorem exists_notMem_nearEndpointDefects :
    ∃ ft : Fin 2 → ℕ × ℕ, ft ∉ nearEndpointDefects 2 4 := by
  obtain ⟨ft, -, hnot⟩ := exists_mem_admissibleTreeDefects_notMem_nearEndpointDefects
  exact ⟨ft, hnot⟩

end NearEndpointVanishing

end Papers.arxiv_2606_31376

end
