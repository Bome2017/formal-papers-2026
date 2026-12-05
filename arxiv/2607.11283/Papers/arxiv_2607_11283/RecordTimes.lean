module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Labouriau, "Markov Properties of
   $k$-Record Processes via Order Statistics", arXiv:2607.11283v2,
   https://arxiv.org/abs/2607.11283. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11283.Defs
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Quantile
public import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Record Times Associated with the Running Order-Statistic Process $U_n$

This module formalizes Section 4 (`\label{sec:record-times}`) of Rodrigo Labouriau,
*Markov Properties of $k$-Record Processes via Order Statistics* (`arXiv:2607.11283v2`):

1. **Monotonicity and constancy between record times**:
   - `runningKthOrderStat_mono`, `upperOrderStatVec_mono`, `strictlyUpperOrderStatVec_mono`:
     non-decreasing sample paths of $(U_n)_{n \ge k}$ and of each coordinate of $Y_n$.
   - **Lemma 4.6 (`\label{lem:Un-constant-between-records}`)**:
     `runningKthOrderStat_eq_of_mem_Ico_type2RecordTime` (and its ordinary-record counterpart
     `runningKthOrderStat_eq_of_mem_Ico_ordRecordTimeUn`), establishing $U_j = U_{v_n^{(k)}}$
     for all $v_n^{(k)} \le j < v_{n+1}^{(k)}$.
2. **Pathwise comparison and coincidence of $(v_n^{(k)})$ and $(\mu_n^{(k)})$**:
   - **Remark 4.2 (`\label{rem:interpretation-k-records}`)** and
     **Remark 4.4 (`\label{rem:interpretation-Un-records}`)**:
     `kRecordValue_lt_obs_type2RecordTime_add_one_of_forall_exists_gt`,
     `ordRecordTimeUn_lt_add_one_of_forall_exists_gt`,
     `ordRecordValueUn_lt_add_one_of_forall_exists_gt`.
   - **Lemma 4.5 (`\label{lem:vn-le-mun}`) (pathwise)**:
     `type2RecordTime_le_ordRecordTimeUn_of_forall_exists_gt`.
   - **Lemma 4.7 (`\label{lem:mun-le-vn}`) and Theorem 4.8 (`\label{thm:vn-equals-mun}`)
     (pathwise)**:
     `ordRecordTimeUn_le_type2RecordTime_of_pairwise_ne`,
     `type2RecordTime_eq_ordRecordTimeUn_of_pairwise_ne`,
     `kRecordValue_eq_ordRecordValueUn_of_pairwise_ne`.
3. **Measurability and almost-sure coincidence under continuous $F$**:
   - `measurable_type2RecordTime`, `measurable_ordRecordTimeUn`,
     `measurable_kRecordValue`, `measurable_ordRecordValueUn`.
   - `nullSingletonClass_map_of_continuous_cdf`, `ae_pairwise_ne_of_continuous_cdf`,
     `ae_forall_exists_obs_gt_runningKthOrderStat`, `ae_forall_exists_gt_runningKthOrderStat`.
   - **Lemma 4.5 (`\label{lem:vn-le-mun}`)**: `ae_type2RecordTime_le_ordRecordTimeUn`.
   - **Lemma 4.7 (`\label{lem:mun-le-vn}`)**: `ae_ordRecordTimeUn_le_type2RecordTime`.
   - **Theorem 4.8 (`\label{thm:vn-equals-mun}`)**: `ae_type2RecordTime_eq_ordRecordTimeUn`,
     `ae_forall_type2RecordTime_eq_ordRecordTimeUn`, `ae_forall_kRecordValue_eq_ordRecordValueUn`,
     `ae_forall_strictMono_ordRecordValueUn`, `ae_forall_strictMono_kRecordValue`,
     `ae_forall_cdf_kRecordValue_lt_one`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Finset

namespace Papers.arxiv_2607_11283

/-! ### 1. Monotonicity of $(U_n)_{n \ge k}$ and Constancy Between Record Times (Lemma 4.6) -/

/-- The process $(U_n)_{n \ge k}$ is non-decreasing: for $1 \le k \le m \le n$,
$U_m(\omega) \le U_n(\omega)$. -/
theorem runningKthOrderStat_mono {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k m n : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) (ω : Ω) :
    runningKthOrderStat X k m ω ≤ runningKthOrderStat X k n ω := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    exact ih.trans (runningKthOrderStat_le_add_one X hk (hkm.trans hmn) ω)

/-- Each coordinate of the upper order-statistic vector $Y_n = (X_{n-k+1:n}, \dots, X_{n:n})$
is non-decreasing in $n$ for $k \le m \le n$. -/
theorem upperOrderStatVec_mono {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (ω : Ω) (i : Fin k) :
    upperOrderStatVec X k m ω i ≤ upperOrderStatVec X k n ω i := by
  have hi : i.1 < k := i.isLt
  have hm_eq : upperOrderStatVec X k m ω i = runningKthOrderStat X (k - i.1) m ω := by
    rw [upperOrderStatVec_apply, runningKthOrderStat_apply]
    congr 1
    omega
  have hn_eq : upperOrderStatVec X k n ω i = runningKthOrderStat X (k - i.1) n ω := by
    rw [upperOrderStatVec_apply, runningKthOrderStat_apply]
    congr 1
    omega
  rw [hm_eq, hn_eq]
  exact runningKthOrderStat_mono X (by omega) (by omega) hmn ω

/-- Each coordinate of $(X_{n-k+2:n}, \dots, X_{n:n})$ is non-decreasing in $n$ for
$1 \le k \le m \le n$. -/
theorem strictlyUpperOrderStatVec_mono {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k m n : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) (ω : Ω) (i : Fin (k - 1)) :
    strictlyUpperOrderStatVec X k m ω i ≤ strictlyUpperOrderStatVec X k n ω i := by
  rw [strictlyUpperOrderStatVec_eq_upperOrderStatVec_succ X hk hkm ω i,
    strictlyUpperOrderStatVec_eq_upperOrderStatVec_succ X hk (hkm.trans hmn) ω i]
  exact upperOrderStatVec_mono X hkm hmn ω ⟨i.1 + 1, by omega⟩

/-- **Lemma 4.6 (`\label{lem:Un-constant-between-records}`)**:
For $n \ge 1$ and any $j$ satisfying $v_n^{(k)}(\omega) \le j < v_{n+1}^{(k)}(\omega)$ (with
$k \le v_n^{(k)}(\omega)$), one has $U_j(\omega) = U_{v_n^{(k)}(\omega)}(\omega)$. -/
theorem runningKthOrderStat_eq_of_mem_Ico_type2RecordTime {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n j : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {ω : Ω}
    (hkv : k ≤ type2RecordTime X k n ω)
    (hvj : type2RecordTime X k n ω ≤ j)
    (hjv : j < type2RecordTime X k (n + 1) ω) :
    runningKthOrderStat X k j ω = runningKthOrderStat X k (type2RecordTime X k n ω) ω := by
  induction j, hvj using Nat.le_induction with
  | base => rfl
  | succ m hvm ih =>
    have hm_lt : m < type2RecordTime X k (n + 1) ω := Nat.lt_of_succ_lt hjv
    have ihm := ih hm_lt
    have hm1_lt : m + 1 < sInf {r : ℕ | type2RecordTime X k n ω < r ∧
        runningKthOrderStat X k (type2RecordTime X k n ω) ω < X (r - 1) ω} := by
      simpa only [type2RecordTime_add_one X k hn ω] using hjv
    have hnotMem := Nat.notMem_of_lt_sInf hm1_lt
    simp only [Set.mem_ofPred_eq, not_and, not_lt, Nat.add_sub_cancel] at hnotMem
    have hle : X m ω ≤ runningKthOrderStat X k m ω := by
      rw [ihm]
      exact hnotMem (Nat.lt_succ_of_le hvm)
    rw [runningKthOrderStat_add_one_eq_self_of_le X hk (hkv.trans hvm) hle, ihm]

/-- Between consecutive ordinary record times $\mu_n^{(k)}(\omega) \le j < \mu_{n+1}^{(k)}(\omega)$
of $(U_m)_{m \ge k}$, the process $U$ remains constant:
$U_j(\omega) = U_{\mu_n^{(k)}(\omega)}(\omega)$. -/
theorem runningKthOrderStat_eq_of_mem_Ico_ordRecordTimeUn {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n j : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {ω : Ω}
    (hku : k ≤ ordRecordTimeUn X k n ω)
    (huj : ordRecordTimeUn X k n ω ≤ j)
    (hju : j < ordRecordTimeUn X k (n + 1) ω) :
    runningKthOrderStat X k j ω = runningKthOrderStat X k (ordRecordTimeUn X k n ω) ω := by
  rcases eq_or_lt_of_le huj with rfl | hlt
  · rfl
  · apply le_antisymm
    · have hj_lt : j < sInf {r : ℕ | ordRecordTimeUn X k n ω < r ∧
          runningKthOrderStat X k (ordRecordTimeUn X k n ω) ω <
            runningKthOrderStat X k r ω} := by
        simpa only [ordRecordTimeUn_add_one X k hn ω] using hju
      have hnotMem := Nat.notMem_of_lt_sInf hj_lt
      simp only [Set.mem_ofPred_eq, not_and, not_lt] at hnotMem
      exact hnotMem hlt
    · exact runningKthOrderStat_mono X hk hku huj ω

/-! ### 2. Pathwise Record-Time Properties and Comparison (Remarks 4.2 & 4.4, Lemmas 4.5 & 4.7) -/

/-- If $(U_m(\omega))_{m \ge k}$ has unbounded record steps
(`∀ m ≥ k, ∃ j > m, U_m(\omega) < U_j(\omega)`), then every level $U_m(\omega)$ ($m \ge k$) is also
strictly exceeded by some subsequent observation $X_{j}(\omega)$ (`X (j - 1) ω`) with $j > m$. -/
theorem forall_exists_obs_gt_of_forall_exists_runningKthOrderStat_gt {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k : ℕ} (hk : 1 ≤ k) {ω : Ω}
    (hU_rec : ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < runningKthOrderStat X k j ω) :
    ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < X (j - 1) ω := by
  intro m hm
  let S : Set ℕ := {j : ℕ | m < j ∧ runningKthOrderStat X k m ω < runningKthOrderStat X k j ω}
  obtain ⟨j₁, hj₁_gt, hj₁_lt⟩ := hU_rec m hm
  have hne : S.Nonempty := ⟨j₁, hj₁_gt, hj₁_lt⟩
  let j₀ := sInf S
  have hj₀_mem : j₀ ∈ S := Nat.sInf_mem hne
  have hm_lt_j₀ : m < j₀ := hj₀_mem.1
  have hUm_lt : runningKthOrderStat X k m ω < runningKthOrderStat X k j₀ ω := hj₀_mem.2
  have hprev_eq : runningKthOrderStat X k (j₀ - 1) ω = runningKthOrderStat X k m ω := by
    have hm_le : m ≤ j₀ - 1 := by omega
    rcases eq_or_lt_of_le hm_le with heq | hlt
    · rw [← heq]
    · apply le_antisymm
      · have hlt_sInf : j₀ - 1 < sInf S := by
          change j₀ - 1 < j₀
          omega
        have hnotMem := Nat.notMem_of_lt_sInf hlt_sInf
        simp only [S, Set.mem_ofPred_eq, not_and, not_lt] at hnotMem
        exact hnotMem hlt
      · exact runningKthOrderStat_mono X hk hm hm_le ω
  have hstep_lt :
      runningKthOrderStat X k (j₀ - 1) ω < runningKthOrderStat X k (j₀ - 1 + 1) ω := by
    have hj₀_eq : j₀ - 1 + 1 = j₀ := by omega
    simpa only [hprev_eq, hj₀_eq] using hUm_lt
  have hle_obs := runningKthOrderStat_add_one_le_obs_of_lt X hk (by omega : k ≤ j₀ - 1) hstep_lt
  have hj₀_eq : j₀ - 1 + 1 = j₀ := by omega
  rw [hj₀_eq] at hle_obs
  exact ⟨j₀, hm_lt_j₀, hUm_lt.trans_le hle_obs⟩

/-- Under unbounded record steps of $(U_m(\omega))_{m \ge k}$, $\mu_n^{(k)}(\omega) \ge k$ for all
$n \ge 1$. -/
theorem le_ordRecordTimeUn_of_forall_exists_gt {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hU_rec : ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < runningKthOrderStat X k j ω) :
    k ≤ ordRecordTimeUn X k n ω := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    obtain ⟨j, hj_gt, hj_lt⟩ := hU_rec (ordRecordTimeUn X k m ω) ih
    have hmem : ordRecordTimeUn X k (m + 1) ω ∈
        {r : ℕ | ordRecordTimeUn X k m ω < r ∧
          runningKthOrderStat X k (ordRecordTimeUn X k m ω) ω <
            runningKthOrderStat X k r ω} := by
      rw [ordRecordTimeUn_add_one X k hm ω]
      exact Nat.sInf_mem ⟨j, hj_gt, hj_lt⟩
    exact ih.trans (le_of_lt hmem.1)

/-- **Remark 4.4 (`\label{rem:interpretation-Un-records}`) (record times)**:
Under unbounded record steps of $(U_m(\omega))_{m \ge k}$, the ordinary record times satisfy
$\mu_n^{(k)}(\omega) < \mu_{n+1}^{(k)}(\omega)$ for all $n \ge 1$. -/
theorem ordRecordTimeUn_lt_add_one_of_forall_exists_gt {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hU_rec : ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < runningKthOrderStat X k j ω) :
    ordRecordTimeUn X k n ω < ordRecordTimeUn X k (n + 1) ω := by
  have hku := le_ordRecordTimeUn_of_forall_exists_gt X hn hU_rec
  obtain ⟨j, hj_gt, hj_lt⟩ := hU_rec (ordRecordTimeUn X k n ω) hku
  have hmem : ordRecordTimeUn X k (n + 1) ω ∈
      {r : ℕ | ordRecordTimeUn X k n ω < r ∧
        runningKthOrderStat X k (ordRecordTimeUn X k n ω) ω <
          runningKthOrderStat X k r ω} := by
    rw [ordRecordTimeUn_add_one X k hn ω]
    exact Nat.sInf_mem ⟨j, hj_gt, hj_lt⟩
  exact hmem.1

/-- **Remark 4.4 (`\label{rem:interpretation-Un-records}`) (record values)**:
Under unbounded record steps of $(U_m(\omega))_{m \ge k}$, the sequence of record values
$(U_{\mu_n^{(k)}(\omega)}(\omega))_{n \ge 1}$ is strictly increasing. -/
theorem ordRecordValueUn_lt_add_one_of_forall_exists_gt {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hU_rec : ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < runningKthOrderStat X k j ω) :
    ordRecordValueUn X k n ω < ordRecordValueUn X k (n + 1) ω := by
  have hku := le_ordRecordTimeUn_of_forall_exists_gt X hn hU_rec
  obtain ⟨j, hj_gt, hj_lt⟩ := hU_rec (ordRecordTimeUn X k n ω) hku
  have hmem : ordRecordTimeUn X k (n + 1) ω ∈
      {r : ℕ | ordRecordTimeUn X k n ω < r ∧
        runningKthOrderStat X k (ordRecordTimeUn X k n ω) ω <
          runningKthOrderStat X k r ω} := by
    rw [ordRecordTimeUn_add_one X k hn ω]
    exact Nat.sInf_mem ⟨j, hj_gt, hj_lt⟩
  rw [ordRecordValueUn_apply, ordRecordValueUn_apply]
  exact hmem.2

/-- Under unbounded observation exceedances (`∀ m ≥ k, ∃ j > m, U_m(\omega) < X (j - 1) ω`),
$v_n^{(k)}(\omega) \ge k$ for all $n \ge 1$. -/
theorem le_type2RecordTime_of_forall_exists_obs_gt {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hX_rec : ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < X (j - 1) ω) :
    k ≤ type2RecordTime X k n ω := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    obtain ⟨j, hj_gt, hj_lt⟩ := hX_rec (type2RecordTime X k m ω) ih
    have hmem : type2RecordTime X k (m + 1) ω ∈
        {r : ℕ | type2RecordTime X k m ω < r ∧
          runningKthOrderStat X k (type2RecordTime X k m ω) ω < X (r - 1) ω} := by
      rw [type2RecordTime_add_one X k hm ω]
      exact Nat.sInf_mem ⟨j, hj_gt, hj_lt⟩
    exact ih.trans (le_of_lt hmem.1)

/-- Under unbounded observation exceedances, the Type 2 $k$-record times satisfy
$v_n^{(k)}(\omega) < v_{n+1}^{(k)}(\omega)$ for all $n \ge 1$. -/
theorem type2RecordTime_lt_add_one_of_forall_exists_obs_gt {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hX_rec : ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < X (j - 1) ω) :
    type2RecordTime X k n ω < type2RecordTime X k (n + 1) ω := by
  have hkv := le_type2RecordTime_of_forall_exists_obs_gt X hn hX_rec
  obtain ⟨j, hj_gt, hj_lt⟩ := hX_rec (type2RecordTime X k n ω) hkv
  have hmem : type2RecordTime X k (n + 1) ω ∈
      {r : ℕ | type2RecordTime X k n ω < r ∧
        runningKthOrderStat X k (type2RecordTime X k n ω) ω < X (r - 1) ω} := by
    rw [type2RecordTime_add_one X k hn ω]
    exact Nat.sInf_mem ⟨j, hj_gt, hj_lt⟩
  exact hmem.1

/-- **Remark 4.2 (`\label{rem:interpretation-k-records}`)**:
At the next Type 2 $k$-record time $v_{n+1}^{(k)}(\omega)$, the triggering observation
$X_{v_{n+1}^{(k)}(\omega)}(\omega)$ (`X (type2RecordTime X k (n + 1) ω - 1) ω`) strictly exceeds
the current $k$-record value $R_n^{(k)}(\omega) = U_{v_n^{(k)}(\omega)}(\omega)$. -/
theorem kRecordValue_lt_obs_type2RecordTime_add_one_of_forall_exists_obs_gt {Ω : Type*}
    (X : ℕ → Ω → ℝ) {k n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hX_rec : ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < X (j - 1) ω) :
    kRecordValue X k n ω < X (type2RecordTime X k (n + 1) ω - 1) ω := by
  have hkv := le_type2RecordTime_of_forall_exists_obs_gt X hn hX_rec
  obtain ⟨j, hj_gt, hj_lt⟩ := hX_rec (type2RecordTime X k n ω) hkv
  have hmem : type2RecordTime X k (n + 1) ω ∈
      {r : ℕ | type2RecordTime X k n ω < r ∧
        runningKthOrderStat X k (type2RecordTime X k n ω) ω < X (r - 1) ω} := by
    rw [type2RecordTime_add_one X k hn ω]
    exact Nat.sInf_mem ⟨j, hj_gt, hj_lt⟩
  rw [kRecordValue_apply]
  exact hmem.2

/-- **Lemma 4.5 (`\label{lem:vn-le-mun}`) (pathwise)**:
For every sample path $\omega$ along which $(U_m(\omega))_{m \ge k}$ has unbounded record steps,
$v_n^{(k)}(\omega) \le \mu_n^{(k)}(\omega)$ for all $n \ge 1$. -/
theorem type2RecordTime_le_ordRecordTimeUn_of_forall_exists_gt {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {ω : Ω}
    (hU_rec : ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < runningKthOrderStat X k j ω) :
    type2RecordTime X k n ω ≤ ordRecordTimeUn X k n ω := by
  have hX_rec := forall_exists_obs_gt_of_forall_exists_runningKthOrderStat_gt X hk hU_rec
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hkv : k ≤ type2RecordTime X k m ω :=
      le_type2RecordTime_of_forall_exists_obs_gt X hm hX_rec
    have hku : k ≤ ordRecordTimeUn X k m ω :=
      le_ordRecordTimeUn_of_forall_exists_gt X hm hU_rec
    let j := ordRecordTimeUn X k (m + 1) ω
    have hmu_lt_j : ordRecordTimeUn X k m ω < j :=
      ordRecordTimeUn_lt_add_one_of_forall_exists_gt X hm hU_rec
    have hUj_gt : runningKthOrderStat X k (ordRecordTimeUn X k m ω) ω <
        runningKthOrderStat X k j ω := by
      simpa only [ordRecordValueUn_apply] using
        ordRecordValueUn_lt_add_one_of_forall_exists_gt X hm hU_rec
    have hprev_eq :
        runningKthOrderStat X k (j - 1) ω =
          runningKthOrderStat X k (ordRecordTimeUn X k m ω) ω :=
      runningKthOrderStat_eq_of_mem_Ico_ordRecordTimeUn X hk hm hku
        (by omega : ordRecordTimeUn X k m ω ≤ j - 1) (by omega : j - 1 < j)
    have hstep_lt :
        runningKthOrderStat X k (j - 1) ω < runningKthOrderStat X k (j - 1 + 1) ω := by
      have hj_eq : j - 1 + 1 = j := by omega
      simpa only [hprev_eq, hj_eq] using hUj_gt
    have hUj_le_Xj : runningKthOrderStat X k j ω ≤ X (j - 1) ω := by
      have h := runningKthOrderStat_add_one_le_obs_of_lt X hk (by omega : k ≤ j - 1) hstep_lt
      have hj_eq : j - 1 + 1 = j := by omega
      simpa only [hj_eq] using h
    have hUvn_le_Umun :
        runningKthOrderStat X k (type2RecordTime X k m ω) ω ≤
          runningKthOrderStat X k (ordRecordTimeUn X k m ω) ω :=
      runningKthOrderStat_mono X hk hkv ih ω
    have hj_adm : j ∈ {r : ℕ | type2RecordTime X k m ω < r ∧
        runningKthOrderStat X k (type2RecordTime X k m ω) ω < X (r - 1) ω} :=
      ⟨ih.trans_lt hmu_lt_j, (hUvn_le_Umun.trans_lt hUj_gt).trans_le hUj_le_Xj⟩
    rw [type2RecordTime_add_one X k hm ω]
    exact Nat.sInf_le hj_adm

/-- When the observations $(X_i(\omega))_{i \in \mathbb{N}}$ are pairwise distinct, the $k - 1$
upper order statistics $X_{m-k+2:m}(\omega), \dots, X_{m:m}(\omega)$ at any time $m \ge k \ge 1$
strictly exceed $U_m(\omega) = X_{m-k+1:m}(\omega)$. -/
theorem runningKthOrderStat_lt_strictlyUpperOrderStatVec_of_pairwise_ne {Ω : Type*}
    (X : ℕ → Ω → ℝ) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) {ω : Ω}
    (hdist : Pairwise (fun i j ↦ X i ω ≠ X j ω)) (i : Fin (k - 1)) :
    runningKthOrderStat X k m ω < strictlyUpperOrderStatVec X k m ω i := by
  let v : Fin m → ℝ := fun r ↦ X r ω
  have hv_inj : Function.Injective v := by
    intro r₁ r₂ hr
    by_contra hne
    have hval_ne : (r₁ : ℕ) ≠ (r₂ : ℕ) := fun h ↦ hne (Fin.ext h)
    exact hdist hval_ne hr
  have hstrict : StrictMono (v ∘ Tuple.sort v) :=
    (Tuple.monotone_sort v).strictMono_of_injective (hv_inj.comp (Tuple.sort v).injective)
  rw [runningKthOrderStat_eq_orderStatistic X hk hkm ω,
    strictlyUpperOrderStatVec_eq_orderStatistic X hk hkm ω i,
    TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact hstrict (Fin.mk_lt_mk.mpr (by omega))

/-- When the observations $(X_i(\omega))_{i \in \mathbb{N}}$ are pairwise distinct, any observation
$X_j(\omega)$ (`X (j - 1) ω`) with $j > m \ge k \ge 1$ that strictly exceeds $U_m(\omega)$ forces
$U_j(\omega) > U_m(\omega)$ (used in Lemma 4.7, lines 678–684). -/
theorem runningKthOrderStat_lt_of_lt_obs_of_pairwise_ne {Ω : Type*}
    (X : ℕ → Ω → ℝ) {k m j : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmj : m < j) {ω : Ω}
    (hdist : Pairwise (fun r s ↦ X r ω ≠ X s ω))
    (hobs : runningKthOrderStat X k m ω < X (j - 1) ω) :
    runningKthOrderStat X k m ω < runningKthOrderStat X k j ω := by
  have hkm_prev : k ≤ j - 1 := by omega
  have hm_prev : m ≤ j - 1 := by omega
  have hj_eq : j - 1 + 1 = j := by omega
  by_cases hlt : runningKthOrderStat X k m ω < runningKthOrderStat X k (j - 1) ω
  · have hstep := runningKthOrderStat_le_add_one X hk hkm_prev ω
    rw [hj_eq] at hstep
    exact hlt.trans_le hstep
  · push Not at hlt
    have hiff := (lt_runningKthOrderStat_add_one_iff X hk hkm_prev hlt).mpr
    rw [hj_eq] at hiff
    refine hiff ⟨hobs, fun i ↦ ?_⟩
    exact (runningKthOrderStat_lt_strictlyUpperOrderStatVec_of_pairwise_ne
      X hk hkm hdist i).trans_le (strictlyUpperOrderStatVec_mono X hk hkm hm_prev ω i)

/-- Under pairwise distinct observations, unbounded observation exceedances
(`∀ m ≥ k, ∃ j > m, U_m(\omega) < X (j - 1) ω`) are equivalent to unbounded record steps of
$(U_m(\omega))_{m \ge k}$ (`∀ m ≥ k, ∃ j > m, U_m(\omega) < U_j(\omega)`). -/
theorem forall_exists_runningKthOrderStat_gt_of_forall_exists_obs_gt {Ω : Type*}
    (X : ℕ → Ω → ℝ) {k : ℕ} (hk : 1 ≤ k) {ω : Ω}
    (hdist : Pairwise (fun r s ↦ X r ω ≠ X s ω))
    (hX_rec : ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < X (j - 1) ω) :
    ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < runningKthOrderStat X k j ω := by
  intro m hm
  obtain ⟨j, hj_gt, hj_obs⟩ := hX_rec m hm
  exact ⟨j, hj_gt, runningKthOrderStat_lt_of_lt_obs_of_pairwise_ne X hk hm hj_gt hdist hj_obs⟩

/-- **Lemma 4.7 (`\label{lem:mun-le-vn}`) (pathwise)**:
For every sample path $\omega$ with pairwise distinct observations and unbounded observation
exceedances, $\mu_n^{(k)}(\omega) \le v_n^{(k)}(\omega)$ for all $n \ge 1$. -/
theorem ordRecordTimeUn_le_type2RecordTime_of_pairwise_ne {Ω : Type*}
    (X : ℕ → Ω → ℝ) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {ω : Ω}
    (hdist : Pairwise (fun r s ↦ X r ω ≠ X s ω))
    (hX_rec : ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < X (j - 1) ω) :
    ordRecordTimeUn X k n ω ≤ type2RecordTime X k n ω := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hU_rec := forall_exists_runningKthOrderStat_gt_of_forall_exists_obs_gt X hk hdist hX_rec
    have hku : k ≤ ordRecordTimeUn X k m ω :=
      le_ordRecordTimeUn_of_forall_exists_gt X hm hU_rec
    have hkv : k ≤ type2RecordTime X k m ω :=
      le_type2RecordTime_of_forall_exists_obs_gt X hm hX_rec
    let j := type2RecordTime X k (m + 1) ω
    have hvn_lt_j : type2RecordTime X k m ω < j :=
      type2RecordTime_lt_add_one_of_forall_exists_obs_gt X hm hX_rec
    have hXj_gt : runningKthOrderStat X k (type2RecordTime X k m ω) ω < X (j - 1) ω := by
      simpa only [kRecordValue_apply] using
        kRecordValue_lt_obs_type2RecordTime_add_one_of_forall_exists_obs_gt X hm hX_rec
    have hUj_gt :
        runningKthOrderStat X k (type2RecordTime X k m ω) ω < runningKthOrderStat X k j ω :=
      runningKthOrderStat_lt_of_lt_obs_of_pairwise_ne X hk hkv hvn_lt_j hdist hXj_gt
    have hUmun_le_Uvn :
        runningKthOrderStat X k (ordRecordTimeUn X k m ω) ω ≤
          runningKthOrderStat X k (type2RecordTime X k m ω) ω :=
      runningKthOrderStat_mono X hk hku ih ω
    have hj_adm : j ∈ {r : ℕ | ordRecordTimeUn X k m ω < r ∧
        runningKthOrderStat X k (ordRecordTimeUn X k m ω) ω <
          runningKthOrderStat X k r ω} :=
      ⟨ih.trans_lt hvn_lt_j, hUmun_le_Uvn.trans_lt hUj_gt⟩
    rw [ordRecordTimeUn_add_one X k hm ω]
    exact Nat.sInf_le hj_adm

/-- **Theorem 4.8 (`\label{thm:vn-equals-mun}`) (pathwise)**:
For every sample path $\omega$ with pairwise distinct observations and unbounded observation
exceedances, $v_n^{(k)}(\omega) = \mu_n^{(k)}(\omega)$ for all $n \ge 1$. -/
theorem type2RecordTime_eq_ordRecordTimeUn_of_pairwise_ne {Ω : Type*}
    (X : ℕ → Ω → ℝ) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {ω : Ω}
    (hdist : Pairwise (fun r s ↦ X r ω ≠ X s ω))
    (hX_rec : ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < X (j - 1) ω) :
    type2RecordTime X k n ω = ordRecordTimeUn X k n ω := by
  have hU_rec := forall_exists_runningKthOrderStat_gt_of_forall_exists_obs_gt X hk hdist hX_rec
  exact le_antisymm
    (type2RecordTime_le_ordRecordTimeUn_of_forall_exists_gt X hk hn hU_rec)
    (ordRecordTimeUn_le_type2RecordTime_of_pairwise_ne X hk hn hdist hX_rec)

/-- Pathwise coincidence of the Type 2 $k$-record values $R_n^{(k)}(\omega)$ and the ordinary
record values $U_{\mu_n^{(k)}(\omega)}(\omega)$ of $(U_m)_{m \ge k}$ under pairwise distinct
observations and unbounded observation exceedances. -/
theorem kRecordValue_eq_ordRecordValueUn_of_pairwise_ne {Ω : Type*}
    (X : ℕ → Ω → ℝ) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {ω : Ω}
    (hdist : Pairwise (fun r s ↦ X r ω ≠ X s ω))
    (hX_rec : ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < X (j - 1) ω) :
    kRecordValue X k n ω = ordRecordValueUn X k n ω := by
  simp only [kRecordValue_apply, ordRecordValueUn_apply,
    type2RecordTime_eq_ordRecordTimeUn_of_pairwise_ne X hk hn hdist hX_rec]

/-! ### 3. Measurability of Record Times and Record Values -/

private lemma measurable_comp_nat {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {f : Ω → ℕ} (hf : Measurable f) {g : ℕ → Ω → α} (hg : ∀ m, Measurable (g m)) :
    Measurable (fun ω ↦ g (f ω) ω) := by
  intro s hs
  have hpre : (fun ω ↦ g (f ω) ω) ⁻¹' s = ⋃ m : ℕ, f ⁻¹' {m} ∩ g m ⁻¹' s := by
    ext ω
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦ (hf (measurableSet_singleton m)).inter (hg m hs)

private lemma sInf_nat_eq_succ_iff (s : Set ℕ) (m : ℕ) :
    sInf s = m + 1 ↔ m + 1 ∈ s ∧ ∀ j < m + 1, j ∉ s := by
  constructor
  · intro h
    have hne : s.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at h
    refine ⟨h ▸ Nat.sInf_mem hne, fun j hj ↦ ?_⟩
    exact Nat.notMem_of_lt_sInf (h ▸ hj)
  · rintro ⟨hmem, hlt⟩
    have hle : sInf s ≤ m + 1 := Nat.sInf_le hmem
    have hsInf_mem : sInf s ∈ s := Nat.sInf_mem ⟨m + 1, hmem⟩
    by_contra hne
    exact hlt (sInf s) (lt_of_le_of_ne hle hne) hsInf_mem

private lemma measurable_sInf_nat {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → Prop} (hP : ∀ j, MeasurableSet {ω | P j ω}) :
    Measurable (fun ω ↦ sInf {j : ℕ | P j ω}) := by
  classical
  have hsingleton : ∀ m : ℕ, MeasurableSet {ω | sInf {j : ℕ | P j ω} = m} := by
    intro m
    cases m with
    | zero =>
      have h0 : {ω | sInf {j : ℕ | P j ω} = 0} =
          {ω | P 0 ω} ∪ ⋂ j : ℕ, {ω | P j ω}ᶜ := by
        ext ω
        simp [Nat.sInf_eq_zero, Set.eq_empty_iff_forall_notMem]
      rw [h0]
      exact (hP 0).union (MeasurableSet.iInter fun j ↦ (hP j).compl)
    | succ m =>
      have hm : {ω | sInf {j : ℕ | P j ω} = m + 1} =
          {ω | P (m + 1) ω} ∩ ⋂ j : Fin (m + 1), {ω | P j.1 ω}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, sInf_nat_eq_succ_iff, Set.mem_inter_iff,
          Set.mem_iInter, Set.mem_compl_iff]
        exact and_congr_right' ⟨fun h j ↦ h j.1 j.isLt, fun h j hj ↦ h ⟨j, hj⟩⟩
      rw [hm]
      exact (hP (m + 1)).inter (MeasurableSet.iInter fun j ↦ (hP j.1).compl)
  intro s _
  let F : ℕ → Set Ω := fun m ↦ if m ∈ s then {ω | sInf {j : ℕ | P j ω} = m} else ∅
  have hpre : (fun ω ↦ sInf {j : ℕ | P j ω}) ⁻¹' s = ⋃ m : ℕ, F m := by
    ext ω
    simp only [F, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨sInf {j : ℕ | P j ω}, ?_⟩
      simp [h]
    · rintro ⟨m, hm⟩
      by_cases hms : m ∈ s
      · simp only [hms, ↓reduceIte, Set.mem_ofPred_eq] at hm
        rwa [hm]
      · simp [hms] at hm
  rw [hpre]
  refine MeasurableSet.iUnion fun m ↦ ?_
  dsimp only [F]
  split_ifs
  · exact hsingleton m
  · exact MeasurableSet.empty

/-- Measurability of the Type 2 $k$-record time $v_n^{(k)}$. -/
@[fun_prop]
theorem measurable_type2RecordTime {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (k n : ℕ) :
    Measurable (type2RecordTime X k n) := by
  induction n with
  | zero =>
    have h0 : type2RecordTime X k 0 = fun _ : Ω ↦ (0 : ℕ) :=
      funext (type2RecordTime_zero X k)
    rw [h0]
    exact measurable_const
  | succ n ih =>
    cases n with
    | zero =>
      have h1 : type2RecordTime X k 1 = fun _ : Ω ↦ k :=
        funext (type2RecordTime_one X k)
      rw [h1]
      exact measurable_const
    | succ m =>
      have hsucc : type2RecordTime X k (m + 1 + 1) =
          fun ω ↦ sInf {j : ℕ | type2RecordTime X k (m + 1) ω < j ∧
            runningKthOrderStat X k (type2RecordTime X k (m + 1) ω) ω < X (j - 1) ω} :=
        funext (type2RecordTime_add_one X k (Nat.succ_le_succ (Nat.zero_le m)))
      rw [hsucc]
      have hU : Measurable (fun ω ↦ runningKthOrderStat X k (type2RecordTime X k (m + 1) ω) ω) :=
        measurable_comp_nat ih (fun r ↦ measurable_runningKthOrderStat hX k r)
      refine measurable_sInf_nat fun j ↦ ?_
      exact (measurableSet_lt ih measurable_const).inter
        (measurableSet_lt hU (hX (j - 1)))

/-- Measurability of the ordinary record time $\mu_n^{(k)}$ of $(U_m)_{m \ge k}$. -/
@[fun_prop]
theorem measurable_ordRecordTimeUn {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (k n : ℕ) :
    Measurable (ordRecordTimeUn X k n) := by
  induction n with
  | zero =>
    have h0 : ordRecordTimeUn X k 0 = fun _ : Ω ↦ (0 : ℕ) :=
      funext (ordRecordTimeUn_zero X k)
    rw [h0]
    exact measurable_const
  | succ n ih =>
    cases n with
    | zero =>
      have h1 : ordRecordTimeUn X k 1 = fun _ : Ω ↦ k :=
        funext (ordRecordTimeUn_one X k)
      rw [h1]
      exact measurable_const
    | succ m =>
      have hsucc : ordRecordTimeUn X k (m + 1 + 1) =
          fun ω ↦ sInf {j : ℕ | ordRecordTimeUn X k (m + 1) ω < j ∧
            runningKthOrderStat X k (ordRecordTimeUn X k (m + 1) ω) ω <
              runningKthOrderStat X k j ω} :=
        funext (ordRecordTimeUn_add_one X k (Nat.succ_le_succ (Nat.zero_le m)))
      rw [hsucc]
      have hU : Measurable (fun ω ↦ runningKthOrderStat X k (ordRecordTimeUn X k (m + 1) ω) ω) :=
        measurable_comp_nat ih (fun r ↦ measurable_runningKthOrderStat hX k r)
      refine measurable_sInf_nat fun j ↦ ?_
      exact (measurableSet_lt ih measurable_const).inter
        (measurableSet_lt hU (measurable_runningKthOrderStat hX k j))

/-- Measurability of the Type 2 $k$-record value $R_n^{(k)} = U_{v_n^{(k)}}$. -/
@[fun_prop]
theorem measurable_kRecordValue {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (k n : ℕ) :
    Measurable (kRecordValue X k n) := by
  rw [kRecordValue_def]
  exact measurable_comp_nat (measurable_type2RecordTime hX k n)
    (fun r ↦ measurable_runningKthOrderStat hX k r)

/-- Measurability of the ordinary record value $U_{\mu_n^{(k)}}$ of $(U_m)_{m \ge k}$. -/
@[fun_prop]
theorem measurable_ordRecordValueUn {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (k n : ℕ) :
    Measurable (ordRecordValueUn X k n) := by
  rw [ordRecordValueUn_def]
  exact measurable_comp_nat (measurable_ordRecordTimeUn hX k n)
    (fun r ↦ measurable_runningKthOrderStat hX k r)

/-! ### 4. Almost-Sure Verification Under Continuous $F$ (Lemmas 4.5 & 4.7, Theorem 4.8) -/

/-- If the common cumulative distribution function $F = \text{cdf }(P.\text{map }(X_0))$ is
continuous, then the common marginal law $P.\text{map }(X_0)$ is atomless
(`NullSingletonClass`). -/
theorem nullSingletonClass_map_of_continuous_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0)))) :
    NullSingletonClass (P.map (X 0)) := by
  let _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  exact ⟨fun x ↦ (Measure.continuousAt_cdf_iff (P.map (X 0)) x).mp hcont.continuousAt⟩

/-- Under a continuous common CDF $F = \text{cdf }(P.\text{map }(X_0))$, the i.i.d. observations
$(X_i)_{i \in \mathbb{N}}$ are almost surely pairwise distinct. -/
theorem ae_pairwise_ne_of_continuous_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0)))) :
    ∀ᵐ ω ∂P, Pairwise (fun i j ↦ X i ω ≠ X j ω) := by
  let _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : NullSingletonClass (P.map (X 0)) :=
    nullSingletonClass_map_of_continuous_cdf hmeas hcont
  change ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j → X i ω ≠ X j ω
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
  · have hpair_meas : Measurable (fun ω ↦ (X i ω, X j ω)) := (hmeas i).prodMk (hmeas j)
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hset : {ω : Ω | ¬ (i ≠ j → X i ω ≠ X j ω)} =
        (fun ω ↦ (X i ω, X j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
      ext ω
      simp [hij]
    rw [ae_iff, hset, ← Measure.map_apply hpair_meas hdiag,
      (hindep.indepFun hij).map_prod_eq_prod_map_map (hmeas i).aemeasurable (hmeas j).aemeasurable,
      (hident i).map_eq, (hident j).map_eq, Measure.prod_apply hdiag]
    simp

/-- Under a continuous common CDF $F = \text{cdf }(P.\text{map }(X_0))$, almost surely every
observation $X_j$ satisfies $F(X_j) < 1$. -/
theorem ae_forall_cdf_obs_lt_one_of_continuous_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0)))) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, cdf (P.map (X 0)) (X j ω) < 1 := by
  let μ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : NullSingletonClass μ := nullSingletonClass_map_of_continuous_cdf hmeas hcont
  have hμ_ae : ∀ᵐ x ∂μ, cdf (P.map (X 0)) x < 1 := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬ cdf (P.map (X 0)) x < 1} = cdf μ ⁻¹' {1} := by
      ext x
      simp only [Set.mem_ofPred_eq, not_lt, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ le_antisymm (cdf_le_one μ x) h, fun h ↦ h.ge⟩
    rw [hset, ← Measure.map_apply hcont.measurable (measurableSet_singleton 1),
      Measure.cdf_map_eq_volume_restrict μ,
      Measure.restrict_apply (measurableSet_singleton 1)]
    exact measure_mono_null Set.inter_subset_left (Real.volume_singleton)
  rw [ae_all_iff]
  intro j
  have hμ_ae_j : ∀ᵐ x ∂(P.map (X j)), cdf (P.map (X 0)) x < 1 := by
    simpa only [(hident j).map_eq] using hμ_ae
  exact ae_of_ae_map (hmeas j).aemeasurable hμ_ae_j

private lemma exists_rat_gt_and_lt_one_of_continuous {F : ℝ → ℝ} (hcont : Continuous F)
    {x : ℝ} (hx : F x < 1) :
    ∃ q : ℚ, x < (q : ℝ) ∧ F (q : ℝ) < 1 := by
  have hopen : IsOpen (F ⁻¹' Set.Iio (1 : ℝ)) := isOpen_Iio.preimage hcont
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen x hx
  obtain ⟨q, hxq, hq_lt⟩ := exists_rat_btwn (by linarith : x < x + ε / 2)
  refine ⟨q, hxq, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma ae_exists_obs_gt_of_cdf_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (m : ℕ) {y : ℝ}
    (hy : cdf (P.map (X 0)) y < 1) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, y < X (m + n) ω := by
  let μ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  rw [ae_iff]
  push Not
  let A : Set Ω := {ω | ∀ n : ℕ, X (m + n) ω ≤ y}
  change P A = 0
  have hle_pow : ∀ N : ℕ, P A ≤ (ENNReal.ofReal (cdf μ y)) ^ N := by
    intro N
    let S : Finset ℕ := Finset.image (fun n ↦ m + n) (Finset.range N)
    let E : ℕ → Set Ω := fun j ↦ {ω | X j ω ≤ y}
    have hsub : A ⊆ ⋂ j ∈ S, E j := by
      intro ω hω
      rw [Set.mem_iInter₂]
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨n, _, rfl⟩
      exact hω n
    have hmeas_E : ∀ j ∈ S, MeasurableSet[MeasurableSpace.comap (X j) inferInstance] (E j) :=
      fun j _ ↦ ⟨Set.Iic y, measurableSet_Iic, rfl⟩
    have hEj : ∀ j : ℕ, P (E j) = ENNReal.ofReal (cdf μ y) := by
      intro j
      have hmap : P (E j) = (P.map (X j)) (Set.Iic y) :=
        (Measure.map_apply (hmeas j) measurableSet_Iic).symm
      rw [hmap, (hident j).map_eq, ← ofReal_cdf]
    have hcard : S.card = N := by
      change (Finset.image (fun n ↦ m + n) (Finset.range N)).card = N
      rw [Finset.card_image_of_injective _ (add_right_injective m), Finset.card_range]
    calc P A ≤ P (⋂ j ∈ S, E j) := measure_mono hsub
      _ = ∏ j ∈ S, P (E j) := hindep.meas_biInter hmeas_E
      _ = ∏ j ∈ S, ENNReal.ofReal (cdf μ y) := Finset.prod_congr rfl fun j _ ↦ hEj j
      _ = (ENNReal.ofReal (cdf μ y)) ^ S.card := Finset.prod_const _
      _ = (ENNReal.ofReal (cdf μ y)) ^ N := by rw [hcard]
  have hr_lt_one : ENNReal.ofReal (cdf μ y) < 1 :=
    ENNReal.ofReal_lt_one.mpr hy
  have htendsto : Tendsto (fun N : ℕ ↦ (ENNReal.ofReal (cdf μ y)) ^ N) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt_one
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htendsto hle_pow)

/-- Under a continuous common CDF $F = \text{cdf }(P.\text{map }(X_0))$, for every $k \ge 1$,
almost surely for all $m \ge k$ there exists $j > m$ such that $X_j > U_m$. -/
theorem ae_forall_exists_obs_gt_runningKthOrderStat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0))))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < X (j - 1) ω := by
  let μ := P.map (X 0)
  have hae_rat : ∀ᵐ ω ∂P, ∀ (q : ℚ) (m : ℕ), cdf μ (q : ℝ) < 1 →
      ∃ n : ℕ, (q : ℝ) < X (m + n) ω := by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro m
    by_cases hq : cdf μ (q : ℝ) < 1
    · filter_upwards [ae_exists_obs_gt_of_cdf_lt_one hindep hident hmeas m hq] with ω hω _
      exact hω
    · exact Filter.Eventually.of_forall fun _ h ↦ (hq h).elim
  filter_upwards [ae_forall_cdf_obs_lt_one_of_continuous_cdf hident hmeas hcont, hae_rat] with
    ω hcdf hrat m hkm
  have hUm_eq : ∃ i < m, runningKthOrderStat X k m ω = X i ω := by
    rw [runningKthOrderStat_eq_orderStatistic X hk hkm ω, TauCeti.orderStatistic_def]
    let idx := Tuple.sort (fun j : Fin m ↦ X j ω) ⟨m - k, by omega⟩
    exact ⟨idx.1, idx.isLt, rfl⟩
  obtain ⟨i, _, hUm_i⟩ := hUm_eq
  have hcdf_Um : cdf μ (runningKthOrderStat X k m ω) < 1 := by
    rw [hUm_i]
    exact hcdf i
  obtain ⟨q, hUm_lt_q, hq_lt_one⟩ := exists_rat_gt_and_lt_one_of_continuous hcont hcdf_Um
  obtain ⟨n, hq_lt_X⟩ := hrat q m hq_lt_one
  refine ⟨m + n + 1, by omega, ?_⟩
  simpa only [Nat.add_sub_cancel] using hUm_lt_q.trans hq_lt_X

/-- Under a continuous common CDF $F = \text{cdf }(P.\text{map }(X_0))$, for every $k \ge 1$,
almost surely for all $m \ge k$ there exists $j > m$ such that $U_j > U_m$. -/
theorem ae_forall_exists_gt_runningKthOrderStat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0))))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < runningKthOrderStat X k j ω := by
  filter_upwards [ae_pairwise_ne_of_continuous_cdf hindep hident hmeas hcont,
    ae_forall_exists_obs_gt_runningKthOrderStat hindep hident hmeas hcont hk] with ω hdist hX_rec
  exact forall_exists_runningKthOrderStat_gt_of_forall_exists_obs_gt X hk hdist hX_rec

/-- **Lemma 4.5 (`\label{lem:vn-le-mun}`)**:
For all $k \ge 1$ and $n \ge 1$, $v_n^{(k)} \le \mu_n^{(k)}$ almost surely. -/
theorem ae_type2RecordTime_le_ordRecordTimeUn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0))))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P, type2RecordTime X k n ω ≤ ordRecordTimeUn X k n ω := by
  filter_upwards [ae_forall_exists_gt_runningKthOrderStat hindep hident hmeas hcont hk] with
    ω hU_rec
  exact type2RecordTime_le_ordRecordTimeUn_of_forall_exists_gt X hk hn hU_rec

/-- **Lemma 4.7 (`\label{lem:mun-le-vn}`)**:
Assume that $F = \text{cdf }(P.\text{map }(X_0))$ is continuous. Then, for all $k \ge 1$ and
$n \ge 1$, $\mu_n^{(k)} \le v_n^{(k)}$ almost surely. -/
theorem ae_ordRecordTimeUn_le_type2RecordTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0))))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P, ordRecordTimeUn X k n ω ≤ type2RecordTime X k n ω := by
  filter_upwards [ae_pairwise_ne_of_continuous_cdf hindep hident hmeas hcont,
    ae_forall_exists_obs_gt_runningKthOrderStat hindep hident hmeas hcont hk] with ω hdist hX_rec
  exact ordRecordTimeUn_le_type2RecordTime_of_pairwise_ne X hk hn hdist hX_rec

/-- **Theorem 4.8 (`\label{thm:vn-equals-mun}`)**:
Assume that $F = \text{cdf }(P.\text{map }(X_0))$ is continuous. Then, for all $k \ge 1$ and
$n \ge 1$, $v_n^{(k)} = \mu_n^{(k)}$ almost surely. -/
theorem ae_type2RecordTime_eq_ordRecordTimeUn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0))))
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P, type2RecordTime X k n ω = ordRecordTimeUn X k n ω := by
  filter_upwards [ae_type2RecordTime_le_ordRecordTimeUn hindep hident hmeas hcont hk hn,
    ae_ordRecordTimeUn_le_type2RecordTime hindep hident hmeas hcont hk hn] with ω hle hge
  exact le_antisymm hle hge

/-- Simultaneous all-$n$ version of **Theorem 4.8 (`\label{thm:vn-equals-mun}`)**:
under continuous $F$, almost surely $v_n^{(k)} = \mu_n^{(k)}$ for all $n \ge 1$. -/
theorem ae_forall_type2RecordTime_eq_ordRecordTimeUn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0))))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, ∀ n ≥ 1, type2RecordTime X k n ω = ordRecordTimeUn X k n ω := by
  filter_upwards [ae_pairwise_ne_of_continuous_cdf hindep hident hmeas hcont,
    ae_forall_exists_obs_gt_runningKthOrderStat hindep hident hmeas hcont hk] with
    ω hdist hX_rec n hn
  exact type2RecordTime_eq_ordRecordTimeUn_of_pairwise_ne X hk hn hdist hX_rec

/-- Simultaneous all-$n$ coincidence of Type 2 $k$-record values and ordinary record values of
$(U_m)_{m \ge k}$ under continuous $F$ (**Theorem 4.8** and **Section 5**):
almost surely $R_n^{(k)} = U_{\mu_n^{(k)}}$ for all $n \ge 1$. -/
theorem ae_forall_kRecordValue_eq_ordRecordValueUn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0))))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, ∀ n ≥ 1, kRecordValue X k n ω = ordRecordValueUn X k n ω := by
  filter_upwards [ae_forall_type2RecordTime_eq_ordRecordTimeUn hindep hident hmeas hcont hk] with
    ω heq n hn
  simp only [kRecordValue_apply, ordRecordValueUn_apply, heq n hn]

/-- **Remark 4.4 (`\label{rem:interpretation-Un-records}`)**:
Whenever $F = \text{cdf }(P.\text{map }(X_0))$ is continuous, $(U_{\mu_n^{(k)}})_{n \ge 1}$ is
almost surely a strictly increasing sequence. -/
theorem ae_forall_strictMono_ordRecordValueUn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0))))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, ∀ n ≥ 1, ordRecordValueUn X k n ω < ordRecordValueUn X k (n + 1) ω := by
  filter_upwards [ae_forall_exists_gt_runningKthOrderStat hindep hident hmeas hcont hk] with
    ω hU_rec n hn
  exact ordRecordValueUn_lt_add_one_of_forall_exists_gt X hn hU_rec

/-- Whenever $F = \text{cdf }(P.\text{map }(X_0))$ is continuous, the $k$-record value sequence
$(R_n^{(k)})_{n \ge 1}$ is almost surely strictly increasing. -/
theorem ae_forall_strictMono_kRecordValue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0))))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, ∀ n ≥ 1, kRecordValue X k n ω < kRecordValue X k (n + 1) ω := by
  filter_upwards [ae_forall_kRecordValue_eq_ordRecordValueUn hindep hident hmeas hcont hk,
    ae_forall_strictMono_ordRecordValueUn hindep hident hmeas hcont hk] with ω heq hlt n hn
  rw [heq n hn, heq (n + 1) (by omega)]
  exact hlt n hn

/-- Under continuous $F$, almost surely $k \le v_n^{(k)} < v_{n+1}^{(k)}$ for all $n \ge 1$. -/
theorem ae_forall_strictMono_type2RecordTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0))))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, ∀ n ≥ 1,
      k ≤ type2RecordTime X k n ω ∧
        type2RecordTime X k n ω < type2RecordTime X k (n + 1) ω := by
  filter_upwards [ae_forall_exists_obs_gt_runningKthOrderStat hindep hident hmeas hcont hk] with
    ω hX_rec n hn
  exact ⟨le_type2RecordTime_of_forall_exists_obs_gt X hn hX_rec,
    type2RecordTime_lt_add_one_of_forall_exists_obs_gt X hn hX_rec⟩

/-- Under continuous $F$, almost surely $F(R_n^{(k)}) < 1$ for all $n \ge 1$. -/
theorem ae_forall_cdf_kRecordValue_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0))))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, ∀ n ≥ 1, cdf (P.map (X 0)) (kRecordValue X k n ω) < 1 := by
  filter_upwards [ae_forall_cdf_obs_lt_one_of_continuous_cdf hident hmeas hcont,
    ae_forall_exists_obs_gt_runningKthOrderStat hindep hident hmeas hcont hk] with
    ω hcdf hX_rec n hn
  have hkv : k ≤ type2RecordTime X k n ω :=
    le_type2RecordTime_of_forall_exists_obs_gt X hn hX_rec
  rw [kRecordValue_apply, runningKthOrderStat_eq_orderStatistic X hk hkv ω,
    TauCeti.orderStatistic_def]
  exact hcdf (Tuple.sort (fun j : Fin (type2RecordTime X k n ω) ↦ X j ω) ⟨_, by omega⟩).1

end Papers.arxiv_2607_11283
