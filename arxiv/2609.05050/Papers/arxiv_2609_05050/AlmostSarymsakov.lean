module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-Pin Hsu, "Sarymsakov-Type Semigroups
   With Support Dominance and Nested Mixing Cores", arXiv:2609.05050,
   https://arxiv.org/abs/2609.05050. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05050.Preliminaries

/-!
# Section V: Nested Expansion Compatibility and Almost Sarymsakov Matrices

Formalizes Section V core (Definition 2, Proposition 1, Remark 4, Definition 3, Proposition 2,
Theorem 4, and Theorem 5) of `arXiv:2609.05050`:

* **Proposition 1**: Nested-expansion compatibility
  $PQ, QP \in \mathcal{T}_{\mathrm{NE}}(\max\{r_P, r_Q\})$, semigroup closure of
  $\mathcal{T}_{\mathrm{NE}}$, and level sub-ultrametricity
  $\mathrm{lev}_{\mathrm{NE}}(PQ) \le \max\{\mathrm{lev}_{\mathrm{NE}}(P),
  \mathrm{lev}_{\mathrm{NE}}(Q)\}$.
* **Remark 4 (Why access is a separate requirement)**: For every $n \ge 2$, the identity matrix
  satisfies $I_n \in \mathcal{T}_{\mathrm{NE}}(1)$ but is neither scrambling nor SIA.
* **Proposition 2**: Accessible variable-core compatibility
  $PQ, QP \in \mathcal{T}_{\mathrm{AS}}(\max\{r_P, r_Q\})$ and level inequality
  $\mathrm{lev}_{\mathrm{AS}}(PQ) \le \max\{\mathrm{lev}_{\mathrm{AS}}(P),
  \mathrm{lev}_{\mathrm{AS}}(Q)\}$, together with $\mathcal{T}_{\mathrm{AS}}(r) =
  \mathcal{T}_{\mathrm{NE}}(r) \cap \mathcal{T}_{\mathrm{B}}(r)$,
  $\mathcal{T}_{\mathrm{AS}}(n) = \mathcal{T}_0$, and support-upward closure of
  $\mathcal{T}_{\mathrm{AS}}(r)$.
* **Theorem 4**:
  Semigroup closure and SIA property of $\mathcal{T}_{\mathrm{AS}}$, consensus property of
  compact subsets of $\mathcal{T}_{\mathrm{AS}}$, equality $\mathcal{T}_{\mathrm{AS}} =
  \mathcal{T}_0$ for $n \le 2$, and strict inclusion $\mathcal{T}_0 \subsetneq
  \mathcal{T}_{\mathrm{AS}}$ for $n \ge 3$ witnessed by $A_n \in \mathcal{T}_{\mathrm{AS}}(2)
  \setminus \mathcal{T}_0$.
* **Theorem 5**: Universal scrambling-horizon bound $m!$ for the truncated union
  $\mathcal{T}_{\mathrm{AS}}^{[m]}$ ($1 \le m \le n - 1$) and $L_n = (n - 1)(n - 1)!$ for the
  full almost Sarymsakov class $\mathcal{T}_{\mathrm{AS}}$, yielding
  $h_{\mathrm{scr}}(\mathcal{T}_{\mathrm{AS}}) \le L_n$ and the compact-family contraction rate
  with $h = L_n$.
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2609_05050

/-! ### 1. Nested-Expansion Classes, Proposition 1, and Remark 4 -/

/-- Every matrix in $\mathcal{T}_{\mathrm{NE}}(r)$ is row-stochastic. -/
theorem mem_rowStochastic_of_mem_nestedExpansionClassAt {n r : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ nestedExpansionClassAt n r) :
    P ∈ rowStochastic ℝ (Fin n) :=
  hP.1

/-- Membership in $\mathcal{T}_{\mathrm{NE}}(r)$ implies $1 \le r \le n$. -/
theorem bounds_of_mem_nestedExpansionClassAt {n r : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ nestedExpansionClassAt n r) :
    1 ≤ r ∧ r ≤ n := by
  obtain ⟨_, hr, _⟩ := hP
  exact hr

/-- At full order $r = n \ge 1$, $\mathcal{T}_{\mathrm{NE}}(n) = \mathcal{T}_0$. -/
theorem nestedExpansionClassAt_self {n : ℕ} (hn : 1 ≤ n) :
    nestedExpansionClassAt n n = SarymsakovClass n := by
  ext P
  rw [mem_nestedExpansionClassAt_iff hn le_rfl, mem_sarymsakovClass_iff]
  have hlead : leadingBlock P n le_rfl = P := by ext i j; rfl
  refine ⟨fun h ↦ ⟨h.1, hlead ▸ h.2.1⟩, fun h ↦ ⟨h.1, hlead.symm ▸ h.2, ?_⟩⟩
  intro s hs
  omega

/-- If $P \in \mathcal{T}_{\mathrm{NE}}(r)$ and $r \le s \le n$, then the leading $s \times s$
block $P^{[s]}$ has the `GE` property. -/
theorem isGE_leadingBlock_of_mem_nestedExpansionClassAt {n r s : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ nestedExpansionClassAt n r)
    (hrs : r ≤ s) (hsn : s ≤ n) :
    IsGE (leadingBlock P s hsn) := by
  obtain ⟨_, ⟨hr1, hrn⟩, hGR, hGE⟩ := hP
  rcases eq_or_lt_of_le hrs with rfl | hrlt
  · exact isGE_of_isGR hGR
  · exact hGE s ⟨hrlt, hsn⟩

/-- Asymmetric product compatibility for nested-expansion classes: if
$P \in \mathcal{T}_{\mathrm{NE}}(r_P)$ and $Q \in \mathcal{T}_{\mathrm{NE}}(r_Q)$, then
$PQ \in \mathcal{T}_{\mathrm{NE}}(\max\{r_P, r_Q\})$
(Proposition 1, Equation (33)). -/
theorem mul_mem_nestedExpansionClassAt_max {n r_P r_Q : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ nestedExpansionClassAt n r_P) (hQ : Q ∈ nestedExpansionClassAt n r_Q) :
    P * Q ∈ nestedExpansionClassAt n (max r_P r_Q) := by
  have ⟨hP_stoch, ⟨hrP1, hrPn⟩, hP_gr, _⟩ := hP
  have ⟨hQ_stoch, ⟨hrQ1, hrQn⟩, hQ_gr, _⟩ := hQ
  have hr1 : 1 ≤ max r_P r_Q := le_trans hrP1 (le_max_left r_P r_Q)
  have hrn : max r_P r_Q ≤ n := max_le hrPn hrQn
  have hPQ_stoch : P * Q ∈ rowStochastic ℝ (Fin n) := Submonoid.mul_mem _ hP_stoch hQ_stoch
  have hP_nn : IsNonneg P := isNonneg_of_mem_rowStochastic hP_stoch
  have hQ_nn : IsNonneg Q := isNonneg_of_mem_rowStochastic hQ_stoch
  have hPQ_nn : IsNonneg (P * Q) := isNonneg_of_mem_rowStochastic hPQ_stoch
  rw [mem_nestedExpansionClassAt_iff hr1 hrn]
  refine ⟨hPQ_stoch, ?_, ?_⟩
  · have hDom : SupportDominates (leadingBlock (P * Q) (max r_P r_Q) hrn)
        (leadingBlock P (max r_P r_Q) hrn * leadingBlock Q (max r_P r_Q) hrn) :=
      supportDominates_leadingBlock_mul hP_nn hQ_nn (max r_P r_Q) hrn
    have hLead_nn : IsNonneg (leadingBlock (P * Q) (max r_P r_Q) hrn) :=
      fun _ _ ↦ hPQ_nn _ _
    rcases max_choice r_P r_Q with hmax | hmax
    · have hP_lead_gr : IsGR (leadingBlock P (max r_P r_Q) hrn) := by
        have h : ∀ (m : ℕ) (hm : m ≤ n), m = r_P → IsGR (leadingBlock P m hm) := by
          rintro _ hm rfl; exact hP_gr
        exact h (max r_P r_Q) hrn hmax
      have hQ_lead_ge : IsGE (leadingBlock Q (max r_P r_Q) hrn) :=
        isGE_leadingBlock_of_mem_nestedExpansionClassAt hQ (le_max_right r_P r_Q) hrn
      exact isGR_of_supportDominates_mul_left hLead_nn hDom hP_lead_gr hQ_lead_ge
    · have hP_lead_ge : IsGE (leadingBlock P (max r_P r_Q) hrn) :=
        isGE_leadingBlock_of_mem_nestedExpansionClassAt hP (le_max_left r_P r_Q) hrn
      have hQ_lead_gr : IsGR (leadingBlock Q (max r_P r_Q) hrn) := by
        have h : ∀ (m : ℕ) (hm : m ≤ n), m = r_Q → IsGR (leadingBlock Q m hm) := by
          rintro _ hm rfl; exact hQ_gr
        exact h (max r_P r_Q) hrn hmax
      exact isGR_of_supportDominates_mul_right hLead_nn hDom hP_lead_ge hQ_lead_gr
  · intro s ⟨hrs, hsn⟩
    have hDom : SupportDominates (leadingBlock (P * Q) s hsn)
        (leadingBlock P s hsn * leadingBlock Q s hsn) :=
      supportDominates_leadingBlock_mul hP_nn hQ_nn s hsn
    have hLead_nn : IsNonneg (leadingBlock (P * Q) s hsn) := fun _ _ ↦ hPQ_nn _ _
    have hP_s : IsGE (leadingBlock P s hsn) :=
      isGE_leadingBlock_of_mem_nestedExpansionClassAt hP
        (le_trans (le_max_left r_P r_Q) hrs.le) hsn
    have hQ_s : IsGE (leadingBlock Q s hsn) :=
      isGE_leadingBlock_of_mem_nestedExpansionClassAt hQ
        (le_trans (le_max_right r_P r_Q) hrs.le) hsn
    exact isGE_of_supportDominates_mul hLead_nn hDom hP_s hQ_s

/-- **Proposition 1 — product compatibility** (`\label{prop:TNEcompatibility}`,
Equation (33)):
If $P \in \mathcal{T}_{\mathrm{NE}}(r_P)$ and $Q \in \mathcal{T}_{\mathrm{NE}}(r_Q)$, then
$PQ, QP \in \mathcal{T}_{\mathrm{NE}}(\max\{r_P, r_Q\})$. -/
theorem prop_TNEcompatibility_mul {n r_P r_Q : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ nestedExpansionClassAt n r_P) (hQ : Q ∈ nestedExpansionClassAt n r_Q) :
    P * Q ∈ nestedExpansionClassAt n (max r_P r_Q) ∧
      Q * P ∈ nestedExpansionClassAt n (max r_P r_Q) :=
  ⟨mul_mem_nestedExpansionClassAt_max hP hQ,
    max_comm r_Q r_P ▸ mul_mem_nestedExpansionClassAt_max hQ hP⟩

/-- **Proposition 1 — semigroup property**:
The full nested-expansion class $\mathcal{T}_{\mathrm{NE}}$ is a matrix semigroup. -/
theorem isMatrixSemigroup_nestedExpansionClass (n : ℕ) :
    IsMatrixSemigroup (nestedExpansionClass n) := by
  intro P Q hP hQ
  rw [mem_nestedExpansionClass_iff] at hP hQ ⊢
  obtain ⟨r_P, hrP, hPr⟩ := hP
  obtain ⟨r_Q, hrQ, hQr⟩ := hQ
  exact ⟨max r_P r_Q,
    ⟨le_trans hrP.1 (le_max_left r_P r_Q), max_le hrP.2 hrQ.2⟩,
    mul_mem_nestedExpansionClassAt_max hPr hQr⟩

/-- If $P \in \mathcal{T}_{\mathrm{NE}}(r)$, then $\mathrm{lev}_{\mathrm{NE}}(P) \le r$. -/
theorem nestedExpansionLevel_le_of_mem {n r : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ nestedExpansionClassAt n r) :
    nestedExpansionLevel P ≤ r :=
  Nat.sInf_le hP

/-- For any $P \in \mathcal{T}_{\mathrm{NE}}$, the minimum level $\mathrm{lev}_{\mathrm{NE}}(P)$
satisfies $1 \le \mathrm{lev}_{\mathrm{NE}}(P) \le n$ and
$P \in \mathcal{T}_{\mathrm{NE}}(\mathrm{lev}_{\mathrm{NE}}(P))$. -/
theorem nestedExpansionLevel_mem {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ nestedExpansionClass n) :
    (1 ≤ nestedExpansionLevel P ∧ nestedExpansionLevel P ≤ n) ∧
      P ∈ nestedExpansionClassAt n (nestedExpansionLevel P) := by
  rw [mem_nestedExpansionClass_iff] at hP
  obtain ⟨r, _, hPr⟩ := hP
  have hmem : P ∈ nestedExpansionClassAt n (nestedExpansionLevel P) :=
    Nat.sInf_mem (s := {r : ℕ | P ∈ nestedExpansionClassAt n r}) ⟨r, hPr⟩
  exact ⟨bounds_of_mem_nestedExpansionClassAt hmem, hmem⟩

/-- **Proposition 1 — level inequality** (`\label{prop:TNEcompatibility}`,
Equation (34)):
For $P, Q \in \mathcal{T}_{\mathrm{NE}}$,
$\mathrm{lev}_{\mathrm{NE}}(PQ) \le \max\{\mathrm{lev}_{\mathrm{NE}}(P),
\mathrm{lev}_{\mathrm{NE}}(Q)\}$. -/
theorem prop_TNEcompatibility_level {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ nestedExpansionClass n) (hQ : Q ∈ nestedExpansionClass n) :
    nestedExpansionLevel (P * Q) ≤ max (nestedExpansionLevel P) (nestedExpansionLevel Q) :=
  nestedExpansionLevel_le_of_mem
    (mul_mem_nestedExpansionClassAt_max (nestedExpansionLevel_mem hP).2
      (nestedExpansionLevel_mem hQ).2)

/-- Full statement of **Proposition 1 (Nested-expansion closure)**. -/
theorem prop_TNEcompatibility (n : ℕ) :
    (∀ {r_P r_Q : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ},
      P ∈ nestedExpansionClassAt n r_P → Q ∈ nestedExpansionClassAt n r_Q →
      P * Q ∈ nestedExpansionClassAt n (max r_P r_Q) ∧
        Q * P ∈ nestedExpansionClassAt n (max r_P r_Q)) ∧
    IsMatrixSemigroup (nestedExpansionClass n) ∧
    (∀ {P Q : Matrix (Fin n) (Fin n) ℝ},
      P ∈ nestedExpansionClass n → Q ∈ nestedExpansionClass n →
      nestedExpansionLevel (P * Q) ≤ max (nestedExpansionLevel P) (nestedExpansionLevel Q)) :=
  ⟨fun hP hQ ↦ prop_TNEcompatibility_mul hP hQ,
    isMatrixSemigroup_nestedExpansionClass n,
    fun hP hQ ↦ prop_TNEcompatibility_level hP hQ⟩

/-- **Remark 4 (Why access is a separate requirement — $I_n \in \mathcal{T}_{\mathrm{NE}}(1)$)**:
For every $n \ge 1$, the identity matrix $I_n$ belongs to $\mathcal{T}_{\mathrm{NE}}(1)$. -/
theorem one_mem_nestedExpansionClassAt_one {n : ℕ} (hn : 1 ≤ n) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ∈ nestedExpansionClassAt n 1 := by
  rw [mem_nestedExpansionClassAt_iff le_rfl hn]
  have h1_stoch : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ rowStochastic ℝ (Fin n) := Submonoid.one_mem _
  have hLeadOne : ∀ (s : ℕ) (hs : s ≤ n),
      leadingBlock (1 : Matrix (Fin n) (Fin n) ℝ) s hs = 1 := by
    intro s hs
    ext i j
    simp [leadingBlock_apply, Matrix.one_apply, Fin.ext_iff]
  refine ⟨h1_stoch, ?_, ?_⟩
  · rw [hLeadOne 1 hn]
    refine ⟨isRowAllowable_of_mem_rowStochastic (Submonoid.one_mem _), fun I J hIJ hI hJ _ ↦ ?_⟩
    obtain ⟨i, hi⟩ := hI
    obtain ⟨j, hj⟩ := hJ
    have hij : i = j := Subsingleton.elim i j
    subst hij
    exact False.elim (Finset.disjoint_left.mp hIJ hi hj)
  · intro s ⟨_, hsn⟩
    rw [hLeadOne s hsn]
    refine ⟨isRowAllowable_of_mem_rowStochastic (Submonoid.one_mem _), fun I J _ _ _ _ ↦ ?_⟩
    have hConseq : ∀ S : Finset (Fin s),
        consequentSet (1 : Matrix (Fin s) (Fin s) ℝ) S = S := by
      intro S
      ext x
      simp only [mem_consequentSet_iff, Matrix.one_apply]
      refine ⟨fun ⟨i, hi, hpos⟩ ↦ ?_, fun hx ↦ ⟨x, hx, by simp⟩⟩
      by_cases hix : i = x
      · exact hix ▸ hi
      · simp [hix] at hpos
    rw [hConseq I, hConseq J]

/-- **Remark 4 (Why access is a separate requirement — $I_n$ is not scrambling, SIA, or
consensus generating)**:
For $n \ge 2$, the identity matrix $I_n \in \mathcal{T}_{\mathrm{NE}}(1)$ is neither scrambling,
nor SIA, nor consensus generating. -/
theorem not_isScrambling_and_not_isSIA_one_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ¬IsScrambling (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      ¬IsSIA (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      ¬IsConsensusSet ({(1 : Matrix (Fin n) (Fin n) ℝ)} : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  have hnot_scr : ¬IsScrambling (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rintro ⟨_, hscr⟩
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    obtain ⟨k, hk0, hk1⟩ := hscr i₀ i₁
    simp only [Matrix.one_apply] at hk0 hk1
    by_cases h0 : i₀ = k
    · have h1 : i₁ ≠ k := by
        intro h1
        have : i₀.1 = i₁.1 := congrArg Fin.val (h0.trans h1.symm)
        simp [i₀, i₁] at this
      simp [h1] at hk1
    · simp [h0] at hk0
  have hnot_sia : ¬IsSIA (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [isSIA_iff_exists_pow_isScrambling (Submonoid.one_mem _)]
    rintro ⟨k, _, hscr⟩
    rw [one_pow] at hscr
    exact hnot_scr hscr
  refine ⟨hnot_scr, hnot_sia, fun hCons ↦ ?_⟩
  let x₀ : Fin n → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
  obtain ⟨c, hc⟩ := hCons.2 (fun _ ↦ 1) (fun _ ↦ rfl) x₀
  have htraj : ∀ k : ℕ, stateTrajectory (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x₀ k = x₀ := by
    intro k
    induction k with
    | zero => exact stateTrajectory_zero _ _
    | succ k ih => rw [stateTrajectory_succ, ih, Matrix.one_mulVec]
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ x₀) Filter.atTop (nhds (Function.const (Fin n) c)) :=
    (Filter.tendsto_congr htraj).mp hc
  have hx_eq : x₀ = Function.const (Fin n) c := tendsto_nhds_unique tendsto_const_nhds hconst
  have h0 : (1 : ℝ) = c := by simpa [x₀] using congrFun hx_eq ⟨0, by omega⟩
  have h1 : (0 : ℝ) = c := by
    have h := congrFun hx_eq ⟨1, by omega⟩
    simp only [x₀, Function.const_apply] at h
    norm_num at h
    exact h
  linarith

/-! ### 2. Almost Sarymsakov Classes and Proposition 2 -/

/-- Set equality $\mathcal{T}_{\mathrm{AS}}(r) = \mathcal{T}_{\mathrm{NE}}(r) \cap
\mathcal{T}_{\mathrm{B}}(r)$ (Section V, p. 5, l. 519). -/
theorem almostSarymsakovClassAt_eq_inter (n r : ℕ) :
    almostSarymsakovClassAt n r = nestedExpansionClassAt n r ∩ fixedCoreBlockClass n r := by
  ext P
  simp only [almostSarymsakovClassAt_def, nestedExpansionClassAt_def, fixedCoreBlockClass_def,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hP_stoch, ⟨hr1, hrn⟩, hGR, hGE⟩, _, hRA⟩
    exact ⟨⟨hP_stoch, ⟨hr1, hrn⟩, hGR, hGE⟩, ⟨hP_stoch, ⟨hr1, hrn⟩, hGR, hRA⟩⟩
  · rintro ⟨⟨hP_stoch, ⟨hr1, hrn⟩, hGR, hGE⟩, ⟨_, _, _, hRA⟩⟩
    exact ⟨⟨hP_stoch, ⟨hr1, hrn⟩, hGR, hGE⟩, ⟨hr1, hrn⟩, hRA⟩

/-- Every matrix in $\mathcal{T}_{\mathrm{AS}}(r)$ belongs to $\mathcal{T}_{\mathrm{NE}}(r)$. -/
theorem almostSarymsakovClassAt_subset_nestedExpansionClassAt (n r : ℕ) :
    almostSarymsakovClassAt n r ⊆ nestedExpansionClassAt n r := by
  rw [almostSarymsakovClassAt_eq_inter]
  exact Set.inter_subset_left

/-- Every matrix in $\mathcal{T}_{\mathrm{AS}}(r)$ belongs to $\mathcal{T}_{\mathrm{B}}(r)$. -/
theorem almostSarymsakovClassAt_subset_fixedCoreBlockClass (n r : ℕ) :
    almostSarymsakovClassAt n r ⊆ fixedCoreBlockClass n r := by
  rw [almostSarymsakovClassAt_eq_inter]
  exact Set.inter_subset_right

/-- Every matrix in $\mathcal{T}_{\mathrm{AS}}(r)$ is row-stochastic. -/
theorem mem_rowStochastic_of_mem_almostSarymsakovClassAt {n r : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ almostSarymsakovClassAt n r) :
    P ∈ rowStochastic ℝ (Fin n) :=
  hP.1.1

/-- Every matrix in $\mathcal{T}_{\mathrm{AS}}$ is row-stochastic. -/
theorem almostSarymsakovClass_subset_rowStochastic (n : ℕ) :
    almostSarymsakovClass n ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  intro P hP
  rw [mem_almostSarymsakovClass_iff] at hP
  obtain ⟨r, _, hPr⟩ := hP
  exact mem_rowStochastic_of_mem_almostSarymsakovClassAt hPr

/-- Every matrix in $\mathcal{T}_{\mathrm{AS}}^{[m]}$ is row-stochastic. -/
theorem almostSarymsakovTruncated_subset_rowStochastic (n m : ℕ) :
    almostSarymsakovTruncated n m ⊆
      (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  intro P hP
  rw [mem_almostSarymsakovTruncated_iff] at hP
  obtain ⟨r, _, hPr⟩ := hP
  exact mem_rowStochastic_of_mem_almostSarymsakovClassAt hPr

/-- Membership in $\mathcal{T}_{\mathrm{AS}}(r)$ implies $1 \le r \le n$. -/
theorem bounds_of_mem_almostSarymsakovClassAt {n r : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ almostSarymsakovClassAt n r) :
    1 ≤ r ∧ r ≤ n :=
  bounds_of_mem_nestedExpansionClassAt hP.1

/-- At full order $r = n \ge 1$, $\mathcal{T}_{\mathrm{AS}}(n) = \mathcal{T}_0$
(Section V, p. 5, l. 520). -/
theorem almostSarymsakovClassAt_self {n : ℕ} (hn : 1 ≤ n) :
    almostSarymsakovClassAt n n = SarymsakovClass n := by
  rw [almostSarymsakovClassAt_eq_inter, nestedExpansionClassAt_self hn,
    fixedCoreBlockClass_self hn, Set.inter_self]

/-- For $n \ge 1$, the classical Sarymsakov class $\mathcal{T}_0$ is contained in
$\mathcal{T}_{\mathrm{AS}}$ (Section V, p. 5, l. 520). -/
theorem sarymsakovClass_subset_almostSarymsakovClass {n : ℕ} (hn : 1 ≤ n) :
    SarymsakovClass n ⊆ almostSarymsakovClass n := by
  intro P hP
  rw [mem_almostSarymsakovClass_iff]
  exact ⟨n, ⟨hn, le_rfl⟩, (almostSarymsakovClassAt_self hn).symm ▸ hP⟩

/-- Each nested-expansion level $\mathcal{T}_{\mathrm{NE}}(r)$ is support-upward closed within
$\mathcal{S}_n$. -/
theorem supportUpward_nestedExpansionClassAt {n r : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ nestedExpansionClassAt n r)
    (hQ : Q ∈ rowStochastic ℝ (Fin n)) (hQP : SupportDominates Q P) :
    Q ∈ nestedExpansionClassAt n r := by
  obtain ⟨_, ⟨hr1, hrn⟩, hP_gr, hP_ge⟩ := hP
  rw [mem_nestedExpansionClassAt_iff hr1 hrn]
  have hQ_nn : IsNonneg Q := isNonneg_of_mem_rowStochastic hQ
  have hDomLead : ∀ (s : ℕ) (hs : s ≤ n),
      SupportDominates (leadingBlock Q s hs) (leadingBlock P s hs) := by
    intro s hs
    rw [supportDominates_iff]
    intro i j hij
    exact supportDominates_iff.mp hQP _ _ hij
  have hQ_lead_r_ra : IsRowAllowable (leadingBlock Q r hrn) :=
    isRowAllowable_of_supportDominates (fun _ _ ↦ hQ_nn _ _) hP_gr.1 (hDomLead r hrn)
  refine ⟨hQ, IsGR.of_supportDominates hQ_lead_r_ra (hDomLead r hrn) hP_gr, ?_⟩
  intro s hs
  have hPs := hP_ge s hs
  have hQ_lead_s_ra : IsRowAllowable (leadingBlock Q s hs.2) :=
    isRowAllowable_of_supportDominates (fun _ _ ↦ hQ_nn _ _) hPs.1 (hDomLead s hs.2)
  exact IsGE.of_supportDominates hQ_lead_s_ra (hDomLead s hs.2) hPs

/-- Each accessible level $\mathcal{T}_{\mathrm{AS}}(r)$ is support-upward closed within
$\mathcal{S}_n$ (Section V, p. 5, l. 520). -/
theorem supportUpward_almostSarymsakovClassAt {n r : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ almostSarymsakovClassAt n r)
    (hQ : Q ∈ rowStochastic ℝ (Fin n)) (hQP : SupportDominates Q P) :
    Q ∈ almostSarymsakovClassAt n r := by
  obtain ⟨hr1, hrn⟩ := bounds_of_mem_almostSarymsakovClassAt hP
  rw [mem_almostSarymsakovClassAt_iff hr1 hrn] at hP ⊢
  refine ⟨supportUpward_nestedExpansionClassAt hP.1 hQ hQP, ?_⟩
  have hQ_nn : IsNonneg Q := isNonneg_of_mem_rowStochastic hQ
  have hDomLL : SupportDominates (lowerLeftBlock Q r hrn) (lowerLeftBlock P r hrn) := by
    rw [supportDominates_iff]
    intro i j hij
    exact supportDominates_iff.mp hQP _ _ hij
  exact isRowAllowable_of_supportDominates (fun _ _ ↦ hQ_nn _ _) hP.2 hDomLL

/-- Access extension to larger core orders (Proof of Proposition 2, p. 5, l. 535):
if $r_P \le r \le n$ and $P_{21}^{[r_P]}$ is row-allowable, then $P_{21}^{[r]}$ is
row-allowable. -/
theorem isRowAllowable_lowerLeftBlock_of_le {n r_P r : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsNonneg P)
    (hr : r_P ≤ r) (hrn : r ≤ n)
    (hLL : IsRowAllowable (lowerLeftBlock P r_P (hr.trans hrn))) :
    IsRowAllowable (lowerLeftBlock P r hrn) := by
  refine ⟨fun _ _ ↦ hP _ _, fun i ↦ ?_⟩
  let i' : Fin (n - r_P) := ⟨(r - r_P) + i.1, by omega⟩
  obtain ⟨j, hj⟩ := hLL.2 i'
  refine ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩, ?_⟩
  have hrow : (⟨r + i.1, by omega⟩ : Fin n) = ⟨r_P + i'.1, by omega⟩ := by
    ext
    dsimp [i']
    omega
  simpa [lowerLeftBlock_apply, hrow] using hj

/-- Asymmetric product compatibility for almost Sarymsakov classes: if
$P \in \mathcal{T}_{\mathrm{AS}}(r_P)$ and $Q \in \mathcal{T}_{\mathrm{AS}}(r_Q)$, then
$PQ \in \mathcal{T}_{\mathrm{AS}}(\max\{r_P, r_Q\})$
(Proposition 2, Equation (35)). -/
theorem mul_mem_almostSarymsakovClassAt_max {n r_P r_Q : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ almostSarymsakovClassAt n r_P) (hQ : Q ∈ almostSarymsakovClassAt n r_Q) :
    P * Q ∈ almostSarymsakovClassAt n (max r_P r_Q) := by
  obtain ⟨hrP1, hrPn⟩ := bounds_of_mem_almostSarymsakovClassAt hP
  obtain ⟨hrQ1, hrQn⟩ := bounds_of_mem_almostSarymsakovClassAt hQ
  have hr1 : 1 ≤ max r_P r_Q := le_trans hrP1 (le_max_left r_P r_Q)
  have hrn : max r_P r_Q ≤ n := max_le hrPn hrQn
  rw [mem_almostSarymsakovClassAt_iff hrP1 hrPn] at hP
  rw [mem_almostSarymsakovClassAt_iff hrQ1 hrQn] at hQ
  rw [mem_almostSarymsakovClassAt_iff hr1 hrn]
  have hPQ_ne : P * Q ∈ nestedExpansionClassAt n (max r_P r_Q) :=
    mul_mem_nestedExpansionClassAt_max hP.1 hQ.1
  refine ⟨hPQ_ne, ?_⟩
  have hP_nn : IsNonneg P :=
    isNonneg_of_mem_rowStochastic (mem_rowStochastic_of_mem_nestedExpansionClassAt hP.1)
  have hQ_nn : IsNonneg Q :=
    isNonneg_of_mem_rowStochastic (mem_rowStochastic_of_mem_nestedExpansionClassAt hQ.1)
  have hPQ_nn : IsNonneg (P * Q) :=
    isNonneg_of_mem_rowStochastic (mem_rowStochastic_of_mem_nestedExpansionClassAt hPQ_ne)
  have hP21_ra : IsRowAllowable (lowerLeftBlock P (max r_P r_Q) hrn) :=
    isRowAllowable_lowerLeftBlock_of_le hP_nn (le_max_left r_P r_Q) hrn hP.2
  have hQ11_ra : IsRowAllowable (leadingBlock Q (max r_P r_Q) hrn) :=
    (isGE_leadingBlock_of_mem_nestedExpansionClassAt hQ.1 (le_max_right r_P r_Q) hrn).1
  have hDom : SupportDominates (lowerLeftBlock (P * Q) (max r_P r_Q) hrn)
      (lowerLeftBlock P (max r_P r_Q) hrn * leadingBlock Q (max r_P r_Q) hrn) := by
    rw [lowerLeftBlock_mul]
    exact supportDominates_add_left
      (isNonneg_mul (fun _ _ ↦ hP_nn _ _) (fun _ _ ↦ hQ_nn _ _))
  exact isRowAllowable_of_supportDominates (fun _ _ ↦ hPQ_nn _ _)
    (isRowAllowable_mul hP21_ra hQ11_ra) hDom

/-- **Proposition 2 — product compatibility** (`\label{prop:TAScompatibility}`,
Equation (35)):
If $P \in \mathcal{T}_{\mathrm{AS}}(r_P)$ and $Q \in \mathcal{T}_{\mathrm{AS}}(r_Q)$, then
$PQ, QP \in \mathcal{T}_{\mathrm{AS}}(\max\{r_P, r_Q\})$. -/
theorem prop_TAScompatibility_mul {n r_P r_Q : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ almostSarymsakovClassAt n r_P) (hQ : Q ∈ almostSarymsakovClassAt n r_Q) :
    P * Q ∈ almostSarymsakovClassAt n (max r_P r_Q) ∧
      Q * P ∈ almostSarymsakovClassAt n (max r_P r_Q) :=
  ⟨mul_mem_almostSarymsakovClassAt_max hP hQ,
    max_comm r_Q r_P ▸ mul_mem_almostSarymsakovClassAt_max hQ hP⟩

/-- If $P \in \mathcal{T}_{\mathrm{AS}}(r)$, then $\mathrm{lev}_{\mathrm{AS}}(P) \le r$. -/
theorem almostSarymsakovLevel_le_of_mem {n r : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ almostSarymsakovClassAt n r) :
    almostSarymsakovLevel P ≤ r :=
  Nat.sInf_le hP

/-- For any $P \in \mathcal{T}_{\mathrm{AS}}$, the minimum level $\mathrm{lev}_{\mathrm{AS}}(P)$
satisfies $1 \le \mathrm{lev}_{\mathrm{AS}}(P) \le n$ and
$P \in \mathcal{T}_{\mathrm{AS}}(\mathrm{lev}_{\mathrm{AS}}(P))$. -/
theorem almostSarymsakovLevel_mem {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ almostSarymsakovClass n) :
    (1 ≤ almostSarymsakovLevel P ∧ almostSarymsakovLevel P ≤ n) ∧
      P ∈ almostSarymsakovClassAt n (almostSarymsakovLevel P) := by
  rw [mem_almostSarymsakovClass_iff] at hP
  obtain ⟨r, _, hPr⟩ := hP
  have hmem : P ∈ almostSarymsakovClassAt n (almostSarymsakovLevel P) :=
    Nat.sInf_mem (s := {r : ℕ | P ∈ almostSarymsakovClassAt n r}) ⟨r, hPr⟩
  exact ⟨bounds_of_mem_almostSarymsakovClassAt hmem, hmem⟩

/-- **Proposition 2 — level inequality** (`\label{prop:TAScompatibility}`,
Equation (36)):
For $P, Q \in \mathcal{T}_{\mathrm{AS}}$,
$\mathrm{lev}_{\mathrm{AS}}(PQ) \le \max\{\mathrm{lev}_{\mathrm{AS}}(P),
\mathrm{lev}_{\mathrm{AS}}(Q)\}$. -/
theorem prop_TAScompatibility_level {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ almostSarymsakovClass n) (hQ : Q ∈ almostSarymsakovClass n) :
    almostSarymsakovLevel (P * Q) ≤ max (almostSarymsakovLevel P) (almostSarymsakovLevel Q) :=
  almostSarymsakovLevel_le_of_mem
    (mul_mem_almostSarymsakovClassAt_max (almostSarymsakovLevel_mem hP).2
      (almostSarymsakovLevel_mem hQ).2)

/-- Full statement of **Proposition 2 (Accessible variable-core compatibility)**. -/
theorem prop_TAScompatibility (n : ℕ) :
    (∀ {r_P r_Q : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ},
      P ∈ almostSarymsakovClassAt n r_P → Q ∈ almostSarymsakovClassAt n r_Q →
      P * Q ∈ almostSarymsakovClassAt n (max r_P r_Q) ∧
        Q * P ∈ almostSarymsakovClassAt n (max r_P r_Q)) ∧
    (∀ {P Q : Matrix (Fin n) (Fin n) ℝ},
      P ∈ almostSarymsakovClass n → Q ∈ almostSarymsakovClass n →
      almostSarymsakovLevel (P * Q) ≤ max (almostSarymsakovLevel P) (almostSarymsakovLevel Q)) :=
  ⟨fun hP hQ ↦ prop_TAScompatibility_mul hP hQ,
    fun hP hQ ↦ prop_TAScompatibility_level hP hQ⟩

/-! ### 3. Theorem 4: Semigroup Closure, SIA Property, and Strict Dimension Threshold -/

/-- **Theorem 4 — semigroup property**:
The almost Sarymsakov class $\mathcal{T}_{\mathrm{AS}}$ is a matrix semigroup. -/
theorem isMatrixSemigroup_almostSarymsakovClass (n : ℕ) :
    IsMatrixSemigroup (almostSarymsakovClass n) := by
  intro P Q hP hQ
  rw [mem_almostSarymsakovClass_iff] at hP hQ ⊢
  obtain ⟨r_P, hrP, hPr⟩ := hP
  obtain ⟨r_Q, hrQ, hQr⟩ := hQ
  exact ⟨max r_P r_Q,
    ⟨le_trans hrP.1 (le_max_left r_P r_Q), max_le hrP.2 hrQ.2⟩,
    mul_mem_almostSarymsakovClassAt_max hPr hQr⟩

/-- Each fixed-level class $\mathcal{T}_{\mathrm{AS}}(r)$ is a matrix semigroup. -/
theorem isMatrixSemigroup_almostSarymsakovClassAt (n r : ℕ) :
    IsMatrixSemigroup (almostSarymsakovClassAt n r) := by
  intro P Q hP hQ
  simpa using mul_mem_almostSarymsakovClassAt_max hP hQ

/-- Each truncated union $\mathcal{T}_{\mathrm{AS}}^{[m]}$ is a matrix semigroup. -/
theorem isMatrixSemigroup_almostSarymsakovTruncated (n m : ℕ) :
    IsMatrixSemigroup (almostSarymsakovTruncated n m) := by
  intro P Q hP hQ
  rw [mem_almostSarymsakovTruncated_iff] at hP hQ ⊢
  obtain ⟨r_P, hrP, hPr⟩ := hP
  obtain ⟨r_Q, hrQ, hQr⟩ := hQ
  exact ⟨max r_P r_Q,
    ⟨le_trans hrP.1 (le_max_left r_P r_Q), max_le hrP.2 hrQ.2⟩,
    mul_mem_almostSarymsakovClassAt_max hPr hQr⟩

/-- Every matrix in $\mathcal{T}_{\mathrm{AS}}$ is SIA (Proof of Theorem 4, p. 5, l. 555). -/
theorem isSIA_of_mem_almostSarymsakovClass {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ almostSarymsakovClass n) : IsSIA P := by
  rw [mem_almostSarymsakovClass_iff] at hP
  obtain ⟨r, _, hPr⟩ := hP
  exact isSIA_of_mem_fixedCoreBlockClass
    (almostSarymsakovClassAt_subset_fixedCoreBlockClass n r hPr)

/-- Every nonempty finite product of matrices from $\mathcal{T}_{\mathrm{AS}}$ belongs to
$\mathcal{T}_{\mathrm{AS}}$ and is SIA (Proof of Theorem 4, p. 5, l. 555). -/
theorem list_prod_mem_almostSarymsakovClass_and_isSIA {n : ℕ}
    {L : List (Matrix (Fin n) (Fin n) ℝ)} (hNe : L ≠ [])
    (hL : ∀ P ∈ L, P ∈ almostSarymsakovClass n) :
    L.prod ∈ almostSarymsakovClass n ∧ IsSIA L.prod := by
  have hmem : L.prod ∈ almostSarymsakovClass n := by
    induction L with
    | nil => exact False.elim (hNe rfl)
    | cons P T ih =>
      cases T with
      | nil => simpa using hL P List.mem_cons_self
      | cons Q U =>
        rw [List.prod_cons]
        exact isMatrixSemigroup_almostSarymsakovClass n (hL P List.mem_cons_self)
          (ih (List.cons_ne_nil Q U) fun A hA ↦ hL A (List.mem_cons_of_mem P hA))
  exact ⟨hmem, isSIA_of_mem_almostSarymsakovClass hmem⟩

/-- **Theorem 4 — low-dimension equality** (`\label{thm:TASsemigroup}`,
Equation (38)):
For $1 \le n \le 2$, $\mathcal{T}_{\mathrm{AS}} = \mathcal{T}_0$. -/
theorem almostSarymsakovClass_eq_sarymsakovClass_of_le_two {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    almostSarymsakovClass n = SarymsakovClass n := by
  refine Set.Subset.antisymm ?_ (sarymsakovClass_subset_almostSarymsakovClass hn1)
  intro P hP
  rw [mem_almostSarymsakovClass_iff] at hP
  obtain ⟨r, ⟨hr1, hrn⟩, hPr⟩ := hP
  rcases eq_or_lt_of_le hrn with rfl | hrlt
  · rwa [almostSarymsakovClassAt_self hr1] at hPr
  · have hr_eq : r = 1 := by omega
    have hn_eq : n = 2 := by omega
    subst hr_eq hn_eq
    have hPB : P ∈ fixedCoreBlockClass 2 1 :=
      almostSarymsakovClassAt_subset_fixedCoreBlockClass 2 1 hPr
    have hPprod : P ∈ prodSet (fixedCoreBlockClass 2 1) (fixedCoreHorizon 2 1) := by
      refine ⟨[P], by rfl, ?_, by simp⟩
      intro Q hQ
      rcases List.mem_singleton.mp hQ with rfl
      exact hPB
    exact mem_sarymsakovClass_of_mem_scramblingStochasticClass
      (prodSet_fixedCoreBlockClass_subset_scrambling le_rfl le_rfl (by decide) hPprod)

/-- The witness matrix $A_n \in \mathcal{T}_{\mathrm{AS}}(2) \setminus \mathcal{T}_0$ for
$n \ge 3$, with rows $e_i^{\mathsf{T}} A_n = e_1^{\mathsf{T}}$ for $i \in \{1, 2\}$ and
$e_i^{\mathsf{T}} A_n = \frac{1}{2} e_2^{\mathsf{T}} + \frac{1}{2} e_i^{\mathsf{T}}$ for
$i \ge 3$ (Theorem 4, Equation (39)). -/
noncomputable def strictWitnessMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < 2 then
      if j.1 = 0 then (1 : ℝ) else 0
    else
      if j.1 = 1 then (1 / 2 : ℝ) else if j = i then (1 / 2 : ℝ) else 0

/-- Definitional equation for `strictWitnessMatrix`. -/
theorem strictWitnessMatrix_def (n : ℕ) :
    strictWitnessMatrix n =
      Matrix.of fun i j ↦
        if i.1 < 2 then
          if j.1 = 0 then (1 : ℝ) else 0
        else
          if j.1 = 1 then (1 / 2 : ℝ) else if j = i then (1 / 2 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `strictWitnessMatrix`. -/
@[simp]
theorem strictWitnessMatrix_apply (n : ℕ) (i j : Fin n) :
    strictWitnessMatrix n i j =
      if i.1 < 2 then
        if j.1 = 0 then (1 : ℝ) else 0
      else
        if j.1 = 1 then (1 / 2 : ℝ) else if j = i then (1 / 2 : ℝ) else 0 := by rfl

/-- For $n \ge 3$, `strictWitnessMatrix n` is row-stochastic. -/
theorem strictWitnessMatrix_mem_rowStochastic {n : ℕ} (hn : 3 ≤ n) :
    strictWitnessMatrix n ∈ rowStochastic ℝ (Fin n) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [strictWitnessMatrix_apply]
    split_ifs <;> norm_num
  · by_cases hi : i.1 < 2
    · let c₀ : Fin n := ⟨0, by omega⟩
      have hrow : ∀ j : Fin n,
          strictWitnessMatrix n i j = if j = c₀ then (1 : ℝ) else 0 := by
        intro j
        simp [strictWitnessMatrix_apply, hi, c₀, Fin.ext_iff]
      simp_rw [hrow]
      simp
    · let c₁ : Fin n := ⟨1, by omega⟩
      have hic₁ : i ≠ c₁ := by
        intro h
        have : i.1 = 1 := congrArg Fin.val h
        omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hic₁, Finset.mem_univ i⟩)]
      have hc₁ : strictWitnessMatrix n i c₁ = 1 / 2 := by
        simp [strictWitnessMatrix_apply, hi, c₁]
      have hi_val : strictWitnessMatrix n i i = 1 / 2 := by
        have hi1 : i.1 ≠ 1 := by omega
        simp [strictWitnessMatrix_apply, hi, hi1]
      have hrest : ∑ x ∈ (Finset.univ.erase c₁).erase i, strictWitnessMatrix n i x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
        have hxc₁ : x ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hx1 : x.1 ≠ 1 := fun h ↦ hxc₁ (Fin.ext h)
        simp [strictWitnessMatrix_apply, hi, hx1, hxi]
      rw [hc₁, hi_val, hrest]
      ring

private lemma strictWitnessMatrix_GE_card_bound {n s : ℕ} (hs2 : 2 < s) (hsn : s ≤ n)
    {U V : Finset (Fin s)} (hU_ne : U.Nonempty) (hV_ne : V.Nonempty)
    (hU : ∀ u ∈ U, u.1 < 2) (hV : ∀ v ∈ V, 2 ≤ v.1) :
    (U ∪ V).card ≤
      (consequentSet (leadingBlock (strictWitnessMatrix n) s hsn) U ∪
        consequentSet (leadingBlock (strictWitnessMatrix n) s hsn) V).card := by
  let B := leadingBlock (strictWitnessMatrix n) s hsn
  let c₀ : Fin s := ⟨0, by omega⟩
  let c₁ : Fin s := ⟨1, by omega⟩
  have hU_sub : U ⊆ ({c₀, c₁} : Finset (Fin s)) := by
    intro u hu
    have hu2 : u.1 < 2 := hU u hu
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, c₀, c₁]
    omega
  have hU_card : U.card ≤ 2 :=
    (Finset.card_le_card hU_sub).trans (Finset.card_le_two)
  obtain ⟨u₀, hu₀⟩ := hU_ne
  have hc₀_mem : c₀ ∈ consequentSet B U := by
    rw [mem_consequentSet_iff]
    refine ⟨u₀, hu₀, ?_⟩
    have hu₀2 : u₀.1 < 2 := hU u₀ hu₀
    simp [B, leadingBlock_apply, strictWitnessMatrix_apply, hu₀2, c₀]
  obtain ⟨v₀, hv₀⟩ := hV_ne
  have hc₁_mem : c₁ ∈ consequentSet B V := by
    rw [mem_consequentSet_iff]
    refine ⟨v₀, hv₀, ?_⟩
    have hv₀2 : ¬(v₀.1 < 2) := by have := hV v₀ hv₀; omega
    simp [B, leadingBlock_apply, strictWitnessMatrix_apply, hv₀2, c₁]
  have hV_sub : V ⊆ consequentSet B V := by
    intro v hv
    rw [mem_consequentSet_iff]
    refine ⟨v, hv, ?_⟩
    have hv2 : ¬(v.1 < 2) := by have := hV v hv; omega
    have hv1 : v.1 ≠ 1 := by have := hV v hv; omega
    simp [B, leadingBlock_apply, strictWitnessMatrix_apply, hv2, hv1]
  have hIns_sub : insert c₀ (insert c₁ V) ⊆ consequentSet B U ∪ consequentSet B V := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_union_left _ hc₀_mem
    · rcases Finset.mem_insert.mp hx with rfl | hxV
      · exact Finset.mem_union_right _ hc₁_mem
      · exact Finset.mem_union_right _ (hV_sub hxV)
  have hc₁_not_V : c₁ ∉ V := fun h ↦ by
    have := hV c₁ h
    dsimp [c₁] at this
    omega
  have hc₀_not_ins : c₀ ∉ insert c₁ V := by
    rw [Finset.mem_insert, not_or]
    refine ⟨fun h ↦ by have := congrArg Fin.val h; simp [c₀, c₁] at this, fun h ↦ ?_⟩
    have := hV c₀ h
    dsimp [c₀] at this
    omega
  have hIns_card : (insert c₀ (insert c₁ V)).card = V.card + 2 := by
    rw [Finset.card_insert_of_notMem hc₀_not_ins, Finset.card_insert_of_notMem hc₁_not_V]
  calc (U ∪ V).card
      ≤ U.card + V.card := Finset.card_union_le U V
    _ ≤ V.card + 2 := by omega
    _ = (insert c₀ (insert c₁ V)).card := hIns_card.symm
    _ ≤ (consequentSet B U ∪ consequentSet B V).card := Finset.card_le_card hIns_sub

/-- For $n \ge 3$, the witness matrix $A_n$ belongs to $\mathcal{T}_{\mathrm{AS}}(2)$
(Proof of Theorem 4, p. 5, l. 557–565). -/
theorem strictWitnessMatrix_mem_almostSarymsakovClassAt {n : ℕ} (hn : 3 ≤ n) :
    strictWitnessMatrix n ∈ almostSarymsakovClassAt n 2 := by
  have hr1 : 1 ≤ 2 := by decide
  have hrn : 2 ≤ n := by omega
  have hStoch : strictWitnessMatrix n ∈ rowStochastic ℝ (Fin n) :=
    strictWitnessMatrix_mem_rowStochastic hn
  have hNN : IsNonneg (strictWitnessMatrix n) := isNonneg_of_mem_rowStochastic hStoch
  rw [mem_almostSarymsakovClassAt_iff hr1 hrn, mem_nestedExpansionClassAt_iff hr1 hrn]
  refine ⟨⟨hStoch, ?_, ?_⟩, ?_⟩
  · refine isGR_of_isScrambling ⟨⟨fun _ _ ↦ hNN _ _, fun i ↦ ?_⟩, fun i j ↦ ?_⟩
    · refine ⟨⟨0, by decide⟩, ?_⟩
      have hi2 : i.1 < 2 := i.2
      simp [leadingBlock_apply, strictWitnessMatrix_apply, hi2]
    · refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · have hi2 : i.1 < 2 := i.2
        simp [leadingBlock_apply, strictWitnessMatrix_apply, hi2]
      · have hj2 : j.1 < 2 := j.2
        simp [leadingBlock_apply, strictWitnessMatrix_apply, hj2]
  · intro s ⟨hs2, hsn⟩
    let B := leadingBlock (strictWitnessMatrix n) s hsn
    let c₀ : Fin s := ⟨0, by omega⟩
    let c₁ : Fin s := ⟨1, by omega⟩
    have hB_ra : IsRowAllowable B := by
      refine ⟨fun _ _ ↦ hNN _ _, fun i ↦ ?_⟩
      by_cases hi : i.1 < 2
      · refine ⟨c₀, ?_⟩
        simp [B, leadingBlock_apply, strictWitnessMatrix_apply, hi, c₀]
      · refine ⟨c₁, ?_⟩
        simp [B, leadingBlock_apply, strictWitnessMatrix_apply, hi, c₁]
    refine ⟨hB_ra, fun I J _ hI hJ hDisj ↦ ?_⟩
    have hlt_c₀ : ∀ {X : Finset (Fin s)} {x : Fin s},
        x ∈ X → x.1 < 2 → c₀ ∈ consequentSet B X := by
      intro X x hx hx2
      rw [mem_consequentSet_iff]
      refine ⟨x, hx, ?_⟩
      simp [B, leadingBlock_apply, strictWitnessMatrix_apply, hx2, c₀]
    have hge_c₁ : ∀ {X : Finset (Fin s)} {x : Fin s},
        x ∈ X → 2 ≤ x.1 → c₁ ∈ consequentSet B X := by
      intro X x hx hx2
      rw [mem_consequentSet_iff]
      refine ⟨x, hx, ?_⟩
      have hnot : ¬(x.1 < 2) := by omega
      simp [B, leadingBlock_apply, strictWitnessMatrix_apply, hnot, c₁]
    have ⟨i₀, hi₀⟩ := hI
    have ⟨j₀, hj₀⟩ := hJ
    by_cases hi₀2 : i₀.1 < 2
    · have hc₀I : c₀ ∈ consequentSet B I := hlt_c₀ hi₀ hi₀2
      have hJ_ge : ∀ j ∈ J, 2 ≤ j.1 := by
        intro j hj
        by_contra hnot
        have hj2 : j.1 < 2 := by omega
        exact Finset.disjoint_left.mp hDisj hc₀I (hlt_c₀ hj hj2)
      have hc₁J : c₁ ∈ consequentSet B J := hge_c₁ hj₀ (hJ_ge j₀ hj₀)
      have hI_lt : ∀ i ∈ I, i.1 < 2 := by
        intro i hi
        by_contra hnot
        have hi2 : 2 ≤ i.1 := by omega
        exact Finset.disjoint_left.mp hDisj (hge_c₁ hi hi2) hc₁J
      exact strictWitnessMatrix_GE_card_bound hs2 hsn hI hJ hI_lt hJ_ge
    · have hi₀_ge : 2 ≤ i₀.1 := by omega
      have hc₁I : c₁ ∈ consequentSet B I := hge_c₁ hi₀ hi₀_ge
      have hJ_lt : ∀ j ∈ J, j.1 < 2 := by
        intro j hj
        by_contra hnot
        have hj2 : 2 ≤ j.1 := by omega
        exact Finset.disjoint_left.mp hDisj hc₁I (hge_c₁ hj hj2)
      have hc₀J : c₀ ∈ consequentSet B J := hlt_c₀ hj₀ (hJ_lt j₀ hj₀)
      have hI_ge : ∀ i ∈ I, 2 ≤ i.1 := by
        intro i hi
        by_contra hnot
        have hi2 : i.1 < 2 := by omega
        exact Finset.disjoint_left.mp hDisj (hlt_c₀ hi hi2) hc₀J
      have hSwap := strictWitnessMatrix_GE_card_bound hs2 hsn hJ hI hJ_lt hI_ge
      simpa [Finset.union_comm] using hSwap
  · refine ⟨fun _ _ ↦ hNN _ _, fun i ↦ ⟨⟨1, by decide⟩, ?_⟩⟩
    have hi2 : ¬(2 + i.1 < 2) := by omega
    simp [lowerLeftBlock_apply, strictWitnessMatrix_apply, hi2]

/-- For $n \ge 3$, the witness matrix $A_n$ does not belong to the Sarymsakov class
$\mathcal{T}_0$ (Proof of Theorem 4, p. 5, l. 564–565). -/
theorem strictWitnessMatrix_notMem_sarymsakovClass {n : ℕ} (hn : 3 ≤ n) :
    strictWitnessMatrix n ∉ SarymsakovClass n := by
  rintro ⟨_, _, hGR⟩
  let c₀ : Fin n := ⟨0, by omega⟩
  let c₁ : Fin n := ⟨1, by omega⟩
  let c₂ : Fin n := ⟨2, by omega⟩
  let I : Finset (Fin n) := {c₀, c₁}
  let J : Finset (Fin n) := {c₂}
  have hIJ : Disjoint I J := by
    simp [I, J, c₀, c₁, c₂, Fin.ext_iff]
  have hI_ne : I.Nonempty := ⟨c₀, by simp [I]⟩
  have hJ_ne : J.Nonempty := ⟨c₂, by simp [J]⟩
  have hFI : consequentSet (strictWitnessMatrix n) I ⊆ {c₀} := by
    intro j hj
    rw [mem_consequentSet_iff] at hj
    obtain ⟨i, hi, hij⟩ := hj
    have hi2 : i.1 < 2 := by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [c₀, c₁]
    simp only [strictWitnessMatrix_apply, hi2, ↓reduceIte] at hij
    by_cases hj0 : j.1 = 0
    · exact Finset.mem_singleton.mpr (Fin.ext hj0)
    · simp [hj0] at hij
  have hFJ : consequentSet (strictWitnessMatrix n) J ⊆ {c₁, c₂} := by
    intro j hj
    rw [mem_consequentSet_iff] at hj
    obtain ⟨i, hi, hij⟩ := hj
    rw [Finset.mem_singleton] at hi
    subst hi
    have hc₂_not : ¬(c₂.1 < 2) := by simp [c₂]
    simp only [strictWitnessMatrix_apply, hc₂_not, ↓reduceIte] at hij
    by_cases hj1 : j.1 = 1
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hj1))
    · simp only [hj1, ↓reduceIte] at hij
      by_cases hjc₂ : j = c₂
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hjc₂))
      · simp [hjc₂] at hij
  have hDisj012 : Disjoint ({c₀} : Finset (Fin n)) {c₁, c₂} := by
    simp [c₀, c₁, c₂, Fin.ext_iff]
  have hDisjF : Disjoint (consequentSet (strictWitnessMatrix n) I)
      (consequentSet (strictWitnessMatrix n) J) :=
    hDisj012.mono hFI hFJ
  have hSubUnion :
      consequentSet (strictWitnessMatrix n) I ∪ consequentSet (strictWitnessMatrix n) J ⊆
        I ∪ J := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxI | hxJ
    · have hx0 := Finset.mem_singleton.mp (hFI hxI)
      subst hx0
      simp [I]
    · have hx12 := hFJ hxJ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx12
      rcases hx12 with rfl | rfl <;> simp [I, J]
  have hCardLe :
      (consequentSet (strictWitnessMatrix n) I ∪
        consequentSet (strictWitnessMatrix n) J).card ≤ (I ∪ J).card :=
    Finset.card_le_card hSubUnion
  exact not_lt_of_ge hCardLe (hGR I J hIJ hI_ne hJ_ne hDisjF)

/-- **Theorem 4 — high-dimension strict inclusion** (`\label{thm:TASsemigroup}`,
Equation (38)):
For $n \ge 3$, $\mathcal{T}_0 \subsetneq \mathcal{T}_{\mathrm{AS}}$. -/
theorem sarymsakovClass_ssubset_almostSarymsakovClass_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    SarymsakovClass n ⊂ almostSarymsakovClass n := by
  refine ⟨sarymsakovClass_subset_almostSarymsakovClass (by omega), fun hsub ↦ ?_⟩
  have hmem : strictWitnessMatrix n ∈ almostSarymsakovClass n := by
    rw [mem_almostSarymsakovClass_iff]
    exact ⟨2, ⟨by decide, by omega⟩, strictWitnessMatrix_mem_almostSarymsakovClassAt hn⟩
  exact strictWitnessMatrix_notMem_sarymsakovClass hn (hsub hmem)

/-! ### 4. Theorem 5: Universal Scrambling-Horizon Bound and Compact Consensus -/

private lemma mul_list_prod_mem_of_absorb {n : ℕ}
    {H B : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hAbsorb : ∀ P ∈ H, ∀ Q ∈ H ∪ B, P * Q ∈ H ∧ Q * P ∈ H) :
    ∀ (T : List (Matrix (Fin n) (Fin n) ℝ)) {P : Matrix (Fin n) (Fin n) ℝ},
      P ∈ H → (∀ A ∈ T, A ∈ H ∪ B) → P * T.prod ∈ H
  | [], P, hP, _ => by simpa using hP
  | A :: T, P, hP, hT => by
    rw [List.prod_cons, ← Matrix.mul_assoc]
    exact mul_list_prod_mem_of_absorb hAbsorb T
      ((hAbsorb P hP A (hT A List.mem_cons_self)).1)
      (fun X hX ↦ hT X (List.mem_cons_of_mem A hX))

private lemma forall_mem_or_prod_mem_of_absorb {n : ℕ}
    {H B : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hAbsorb : ∀ P ∈ H, ∀ Q ∈ H ∪ B, P * Q ∈ H ∧ Q * P ∈ H) :
    ∀ (L : List (Matrix (Fin n) (Fin n) ℝ)),
      (∀ A ∈ L, A ∈ H ∪ B) → (∀ A ∈ L, A ∈ B) ∨ L.prod ∈ H
  | [], _ => Or.inl fun _ h ↦ False.elim (List.not_mem_nil h)
  | A :: T, hL => by
    have hA : A ∈ H ∪ B := hL A List.mem_cons_self
    have hT : ∀ X ∈ T, X ∈ H ∪ B := fun X hX ↦ hL X (List.mem_cons_of_mem A hX)
    rcases hA with hAH | hAB
    · rw [List.prod_cons]
      exact Or.inr (mul_list_prod_mem_of_absorb hAbsorb T hAH hT)
    · rcases forall_mem_or_prod_mem_of_absorb hAbsorb T hT with hTB | hTH
      · refine Or.inl fun X hX ↦ ?_
        rcases List.mem_cons.mp hX with rfl | hXT
        · exact hAB
        · exact hTB X hXT
      · rw [List.prod_cons]
        exact Or.inr ((hAbsorb T.prod hTH A (Or.inr hAB)).2)

private lemma isScrambling_or_prod_mem_prodSet_of_absorb {n : ℕ} [NeZero n]
    {H B : Set (Matrix (Fin n) (Fin n) ℝ)} {d : ℕ}
    (hHStoch : H ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)))
    (hBStoch : B ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)))
    (hAbsorb : ∀ P ∈ H, ∀ Q ∈ H ∪ B, P * Q ∈ H ∧ Q * P ∈ H)
    (hBScr : prodSet B d ⊆ ScramblingStochasticClass n) :
    ∀ (j : ℕ) {L : List (Matrix (Fin n) (Fin n) ℝ)},
      L.length = j * d → (∀ A ∈ L, A ∈ H ∪ B) →
      IsScrambling L.prod ∨ L.prod ∈ prodSet H j
  | 0, L, hlen, _ => by
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at hlen
    subst hlen
    exact Or.inr ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
  | j + 1, L, hlen, hL => by
    have hHBStoch : ∀ X ∈ H ∪ B, X ∈ rowStochastic ℝ (Fin n) := by
      rintro X (hXH | hXB)
      · exact hHStoch hXH
      · exact hBStoch hXB
    let L₁ := L.take d
    let L₂ := L.drop d
    have hSplit : L = L₁ ++ L₂ := (List.take_append_drop d L).symm
    have hd_le : d ≤ L.length := by
      rw [hlen, Nat.succ_mul]
      exact Nat.le_add_left d (j * d)
    have hL₁_len : L₁.length = d := List.length_take_of_le hd_le
    have hL₂_len : L₂.length = j * d := by
      rw [List.length_drop, hlen, Nat.succ_mul, Nat.add_sub_cancel]
    have hL₁_mem : ∀ A ∈ L₁, A ∈ H ∪ B :=
      fun A hA ↦ hL A (List.mem_of_mem_take hA)
    have hL₂_mem : ∀ A ∈ L₂, A ∈ H ∪ B :=
      fun A hA ↦ hL A (List.mem_of_mem_drop hA)
    have hL₁_stoch : L₁.prod ∈ rowStochastic ℝ (Fin n) :=
      list_prod_mem_rowStochastic fun A hA ↦ hHBStoch A (hL₁_mem A hA)
    have hL₂_stoch : L₂.prod ∈ rowStochastic ℝ (Fin n) :=
      list_prod_mem_rowStochastic fun A hA ↦ hHBStoch A (hL₂_mem A hA)
    have hProdEq : L.prod = L₁.prod * L₂.prod := by
      conv_lhs => rw [hSplit, List.prod_append]
    rcases forall_mem_or_prod_mem_of_absorb hAbsorb L₁ hL₁_mem with hL₁_B | hL₁_H
    · have hL₁_scr : IsScrambling L₁.prod :=
        (hBScr ⟨L₁, hL₁_len, hL₁_B, rfl⟩).2
      rw [hProdEq]
      exact Or.inl (isScrambling_mul_right_of_mem_rowStochastic hL₁_stoch hL₂_stoch hL₁_scr)
    · rcases isScrambling_or_prod_mem_prodSet_of_absorb hHStoch hBStoch hAbsorb hBScr
          j hL₂_len hL₂_mem with hL₂_scr | ⟨M_list, hM_len, hM_mem, hM_prod⟩
      · rw [hProdEq]
        exact Or.inl (isScrambling_mul_left_of_mem_rowStochastic hL₁_stoch hL₂_stoch hL₂_scr)
      · rw [hProdEq]
        refine Or.inr ⟨L₁.prod :: M_list, by simp [hM_len], ?_, by simp [hM_prod]⟩
        intro X hX
        rcases List.mem_cons.mp hX with rfl | hXM
        · exact hL₁_H
        · exact hM_mem X hXM

/-- Block-absorption scrambling lemma underlying **Theorem 5**:
if $H, B \subseteq \mathcal{S}_n$ satisfy that $H$ absorbs $H \cup B$ on both sides, every
$k$-factor product from $H$ is scrambling, and every $d$-factor product from $B$ is scrambling,
then every product of at least $k \cdot d$ matrices from $H \cup B$ is scrambling. -/
theorem isScrambling_list_prod_of_absorb {n : ℕ} [NeZero n]
    {H B : Set (Matrix (Fin n) (Fin n) ℝ)} {k d : ℕ}
    (hHStoch : H ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)))
    (hBStoch : B ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)))
    (hAbsorb : ∀ P ∈ H, ∀ Q ∈ H ∪ B, P * Q ∈ H ∧ Q * P ∈ H)
    (hHScr : prodSet H k ⊆ ScramblingStochasticClass n)
    (hBScr : prodSet B d ⊆ ScramblingStochasticClass n)
    {L : List (Matrix (Fin n) (Fin n) ℝ)}
    (hlen : k * d ≤ L.length) (hL : ∀ A ∈ L, A ∈ H ∪ B) :
    IsScrambling L.prod := by
  have hHBStoch : ∀ X ∈ H ∪ B, X ∈ rowStochastic ℝ (Fin n) := by
    rintro X (hXH | hXB)
    · exact hHStoch hXH
    · exact hBStoch hXB
  let L₁ := L.take (k * d)
  let L₂ := L.drop (k * d)
  have hSplit : L = L₁ ++ L₂ := (List.take_append_drop (k * d) L).symm
  have hL₁_len : L₁.length = k * d := List.length_take_of_le hlen
  have hL₁_mem : ∀ A ∈ L₁, A ∈ H ∪ B := fun A hA ↦ hL A (List.mem_of_mem_take hA)
  have hL₂_mem : ∀ A ∈ L₂, A ∈ H ∪ B := fun A hA ↦ hL A (List.mem_of_mem_drop hA)
  have hL₁_stoch : L₁.prod ∈ rowStochastic ℝ (Fin n) :=
    list_prod_mem_rowStochastic fun A hA ↦ hHBStoch A (hL₁_mem A hA)
  have hL₂_stoch : L₂.prod ∈ rowStochastic ℝ (Fin n) :=
    list_prod_mem_rowStochastic fun A hA ↦ hHBStoch A (hL₂_mem A hA)
  have hL₁_scr : IsScrambling L₁.prod := by
    rcases isScrambling_or_prod_mem_prodSet_of_absorb hHStoch hBStoch hAbsorb hBScr
        k hL₁_len hL₁_mem with hScr | hProdH
    · exact hScr
    · exact (hHScr hProdH).2
  have hProdEq : L.prod = L₁.prod * L₂.prod := by
    conv_lhs => rw [hSplit, List.prod_append]
  rw [hProdEq]
  exact isScrambling_mul_right_of_mem_rowStochastic hL₁_stoch hL₂_stoch hL₁_scr

/-- Run-counting arithmetic bound in the proof of **Theorem 5**
(Equation (42)):
for $m \ge 1$ and $q \le m - 1$, $q + (q + 1)((m - 1)! - 1) \le m! - 1$. -/
theorem runcount_bound_truncated {m q : ℕ} (hm : 1 ≤ m) (hq : q ≤ m - 1) :
    q + (q + 1) * (Nat.factorial (m - 1) - 1) ≤ Nat.factorial m - 1 := by
  have hfac_pos : 1 ≤ Nat.factorial (m - 1) := Nat.factorial_pos (m - 1)
  have hprod_pos : 1 ≤ (q + 1) * Nat.factorial (m - 1) :=
    Nat.mul_pos (Nat.succ_pos q) hfac_pos
  have hsimp : q + (q + 1) * (Nat.factorial (m - 1) - 1) =
      (q + 1) * Nat.factorial (m - 1) - 1 := by
    zify [hfac_pos, hprod_pos]
    ring
  have hm_eq : m * Nat.factorial (m - 1) = Nat.factorial m := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [hsimp, ← hm_eq]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1

/-- Run-counting arithmetic identity in the proof of **Theorem 5** (Equation (43), p. 5, l. 598):
for $n \ge 2$ and $q \le n - 2$,
$q + (q + 1)((n - 1)! - 1) \le (n - 2) + (n - 1)((n - 1)! - 1) = L_n - 1$. -/
theorem runcount_bound_universal {n q : ℕ} (hn : 2 ≤ n) (hq : q ≤ n - 2) :
    q + (q + 1) * (Nat.factorial (n - 1) - 1) ≤
      (n - 2) + (n - 1) * (Nat.factorial (n - 1) - 1) ∧
    (n - 2) + (n - 1) * (Nat.factorial (n - 1) - 1) =
      universalHorizonBound n - 1 := by
  refine ⟨Nat.add_le_add hq (Nat.mul_le_mul_right _ (by omega)), ?_⟩
  have hfac_pos : 1 ≤ Nat.factorial (n - 1) := Nat.factorial_pos (n - 1)
  have hn1 : 1 ≤ n := by omega
  rw [universalHorizonBound_apply]
  have hpos : 1 ≤ (n - 1) * Nat.factorial (n - 1) :=
    Nat.mul_pos (by omega) hfac_pos
  zify [hfac_pos, hpos, hn, hn1]
  ring

private lemma almostSarymsakovTruncated_succ (n m : ℕ) :
    almostSarymsakovTruncated n (m + 1) =
      almostSarymsakovClassAt n (m + 1) ∪ almostSarymsakovTruncated n m := by
  ext P
  simp only [mem_almostSarymsakovTruncated_iff, Set.mem_union]
  constructor
  · rintro ⟨r, ⟨hr1, hrm⟩, hPr⟩
    rcases eq_or_lt_of_le hrm with rfl | hrlt
    · exact Or.inl hPr
    · exact Or.inr ⟨r, ⟨hr1, by omega⟩, hPr⟩
  · rintro (hPm1 | ⟨r, ⟨hr1, hrm⟩, hPr⟩)
    · exact ⟨m + 1, ⟨by omega, le_rfl⟩, hPm1⟩
    · exact ⟨r, ⟨hr1, by omega⟩, hPr⟩

private lemma prodSet_almostSarymsakovTruncated_factorial_subset_scrambling {n : ℕ}
    (hn : 2 ≤ n) :
    ∀ {m : ℕ}, 1 ≤ m → m ≤ n - 1 →
      prodSet (almostSarymsakovTruncated n m) (Nat.factorial m) ⊆
        ScramblingStochasticClass n := by
  have : NeZero n := ⟨by omega⟩
  intro m hm1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  induction k with
  | zero =>
    intro h1n
    have hTrunc1 : almostSarymsakovTruncated n 1 = almostSarymsakovClassAt n 1 := by
      ext P
      simp only [mem_almostSarymsakovTruncated_iff]
      refine ⟨fun ⟨r, ⟨hr1, hrle⟩, hPr⟩ ↦ ?_, fun hP1 ↦ ⟨1, ⟨le_rfl, le_rfl⟩, hP1⟩⟩
      have : r = 1 := by omega
      exact this ▸ hPr
    have hHor1 : Nat.factorial 1 = fixedCoreHorizon n 1 := by
      simp only [Nat.factorial_one, fixedCoreHorizon_apply]
      omega
    rw [hTrunc1, hHor1]
    rintro M ⟨L, hlen, hL, rfl⟩
    exact prodSet_fixedCoreBlockClass_subset_scrambling hn le_rfl (by omega)
      ⟨L, hlen, fun A hA ↦ almostSarymsakovClassAt_subset_fixedCoreBlockClass n 1 (hL A hA), rfl⟩
  | succ k ih =>
    intro hkn
    have hk1 : 1 ≤ k + 1 := by omega
    have hk_le : k + 1 ≤ n - 1 := by omega
    have hIH := ih hk1 hk_le
    rw [almostSarymsakovTruncated_succ n (k + 1), Nat.factorial_succ]
    rintro M ⟨L, hlen, hL, rfl⟩
    have hHStoch : almostSarymsakovClassAt n (k + 1 + 1) ⊆
        (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) :=
      fun _ h ↦ mem_rowStochastic_of_mem_almostSarymsakovClassAt h
    have hBStoch : almostSarymsakovTruncated n (k + 1) ⊆
        (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) :=
      almostSarymsakovTruncated_subset_rowStochastic n (k + 1)
    have hAbsorb : ∀ P ∈ almostSarymsakovClassAt n (k + 1 + 1),
        ∀ Q ∈ almostSarymsakovClassAt n (k + 1 + 1) ∪ almostSarymsakovTruncated n (k + 1),
        P * Q ∈ almostSarymsakovClassAt n (k + 1 + 1) ∧
          Q * P ∈ almostSarymsakovClassAt n (k + 1 + 1) := by
      intro P hP Q hQ
      rcases hQ with hQH | hQB
      · simpa using prop_TAScompatibility_mul hP hQH
      · rw [mem_almostSarymsakovTruncated_iff] at hQB
        obtain ⟨r, ⟨_, hr_le⟩, hQr⟩ := hQB
        have hmax : max (k + 1 + 1) r = k + 1 + 1 := Nat.max_eq_left (by omega)
        simpa [hmax] using prop_TAScompatibility_mul hP hQr
    have hHScr : prodSet (almostSarymsakovClassAt n (k + 1 + 1)) (k + 1 + 1) ⊆
        ScramblingStochasticClass n := by
      have hHor : fixedCoreHorizon n (k + 1 + 1) = k + 1 + 1 := by
        simp only [fixedCoreHorizon_apply]
        omega
      rintro X ⟨LX, hLX_len, hLX_mem, rfl⟩
      exact prodSet_fixedCoreBlockClass_subset_scrambling hn (by omega) (by omega)
        ⟨LX, hLX_len.trans hHor.symm, fun A hA ↦
          almostSarymsakovClassAt_subset_fixedCoreBlockClass n (k + 1 + 1) (hLX_mem A hA), rfl⟩
    have hStoch : L.prod ∈ rowStochastic ℝ (Fin n) := by
      refine list_prod_mem_rowStochastic fun A hA ↦ ?_
      rcases hL A hA with hAH | hAB
      · exact hHStoch hAH
      · exact hBStoch hAB
    exact ⟨hStoch,
      isScrambling_list_prod_of_absorb hHStoch hBStoch hAbsorb hHScr hIH hlen.ge hL⟩

/-- **Theorem 5 — truncated scrambling bound**:
For $n \ge 2$ and $1 \le m \le n - 1$, every product of at least $m!$ matrices from
$\mathcal{T}_{\mathrm{AS}}^{[m]} = \bigcup_{r=1}^m \mathcal{T}_{\mathrm{AS}}(r)$ is scrambling. -/
theorem thm_universal_truncated {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1)
    {L : List (Matrix (Fin n) (Fin n) ℝ)} (hlen : Nat.factorial m ≤ L.length)
    (hL : ∀ P ∈ L, P ∈ almostSarymsakovTruncated n m) :
    IsScrambling L.prod := by
  have : NeZero n := ⟨by omega⟩
  let L₁ := L.take (Nat.factorial m)
  let L₂ := L.drop (Nat.factorial m)
  have hSplit : L = L₁ ++ L₂ := (List.take_append_drop (Nat.factorial m) L).symm
  have hL₁_mem : L₁.prod ∈ prodSet (almostSarymsakovTruncated n m) (Nat.factorial m) :=
    ⟨L₁, List.length_take_of_le hlen, fun A hA ↦ hL A (List.mem_of_mem_take hA), rfl⟩
  have hL₁_scr :=
    prodSet_almostSarymsakovTruncated_factorial_subset_scrambling hn hm1 hmn hL₁_mem
  have hL₂_stoch : L₂.prod ∈ rowStochastic ℝ (Fin n) :=
    list_prod_mem_rowStochastic fun A hA ↦
      almostSarymsakovTruncated_subset_rowStochastic n m (hL A (List.mem_of_mem_drop hA))
  have hProdEq : L.prod = L₁.prod * L₂.prod := by
    conv_lhs => rw [hSplit, List.prod_append]
  rw [hProdEq]
  exact isScrambling_mul_right_of_mem_rowStochastic hL₁_scr.1 hL₂_stoch hL₁_scr.2

/-- Product-set form of **Theorem 5 — truncated scrambling bound**:
for $n \ge 2$, $1 \le m \le n - 1$, and $h \ge m!$,
$(\mathcal{T}_{\mathrm{AS}}^{[m]})^h \subseteq \mathcal{S}_{\mathrm{scr}}$. -/
theorem prodSet_almostSarymsakovTruncated_subset_scrambling {n m h : ℕ}
    (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) (hh : Nat.factorial m ≤ h) :
    prodSet (almostSarymsakovTruncated n m) h ⊆ ScramblingStochasticClass n := by
  rintro M ⟨L, hlen, hL, rfl⟩
  exact ⟨list_prod_mem_rowStochastic fun A hA ↦
    almostSarymsakovTruncated_subset_rowStochastic n m (hL A hA),
    thm_universal_truncated hn hm1 hmn (hlen ▸ hh) hL⟩

/-- **Theorem 5 — universal scrambling bound** (`\label{thm:universal}`,
Equation (40)):
For $n \ge 2$, every product of at least $L_n = (n - 1)(n - 1)!$ almost Sarymsakov matrices of
order $n$ is scrambling. -/
theorem thm_universal_horizon {n : ℕ} (hn : 2 ≤ n)
    {L : List (Matrix (Fin n) (Fin n) ℝ)} (hlen : universalHorizonBound n ≤ L.length)
    (hL : ∀ P ∈ L, P ∈ almostSarymsakovClass n) :
    IsScrambling L.prod := by
  have : NeZero n := ⟨by omega⟩
  have hDecomp : almostSarymsakovClass n =
      almostSarymsakovClassAt n n ∪ almostSarymsakovTruncated n (n - 1) := by
    have hEq : almostSarymsakovClass n = almostSarymsakovTruncated n (n - 1 + 1) := by
      have hn_eq : n - 1 + 1 = n := by omega
      rw [hn_eq, almostSarymsakovClass_def, almostSarymsakovTruncated_def]
    rw [hEq, almostSarymsakovTruncated_succ]
    have hn_eq : n - 1 + 1 = n := by omega
    rw [hn_eq]
  have hHStoch : almostSarymsakovClassAt n n ⊆
      (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    fun _ h ↦ mem_rowStochastic_of_mem_almostSarymsakovClassAt h
  have hBStoch : almostSarymsakovTruncated n (n - 1) ⊆
      (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    almostSarymsakovTruncated_subset_rowStochastic n (n - 1)
  have hAbsorb : ∀ P ∈ almostSarymsakovClassAt n n,
      ∀ Q ∈ almostSarymsakovClassAt n n ∪ almostSarymsakovTruncated n (n - 1),
      P * Q ∈ almostSarymsakovClassAt n n ∧ Q * P ∈ almostSarymsakovClassAt n n := by
    intro P hP Q hQ
    rcases hQ with hQH | hQB
    · simpa using prop_TAScompatibility_mul hP hQH
    · rw [mem_almostSarymsakovTruncated_iff] at hQB
      obtain ⟨r, ⟨_, hr_le⟩, hQr⟩ := hQB
      have hmax : max n r = n := Nat.max_eq_left (by omega)
      simpa [hmax] using prop_TAScompatibility_mul hP hQr
  have hHScr : prodSet (almostSarymsakovClassAt n n) (n - 1) ⊆
      ScramblingStochasticClass n := by
    rw [almostSarymsakovClassAt_self (by omega)]
    exact prodSet_sarymsakovClass_subset_scrambling hn
  have hBScr : prodSet (almostSarymsakovTruncated n (n - 1)) (Nat.factorial (n - 1)) ⊆
      ScramblingStochasticClass n :=
    prodSet_almostSarymsakovTruncated_factorial_subset_scrambling hn (by omega) le_rfl
  exact isScrambling_list_prod_of_absorb hHStoch hBStoch hAbsorb hHScr hBScr
    (by simpa [universalHorizonBound_apply] using hlen)
    (fun A hA ↦ hDecomp ▸ hL A hA)

/-- Product-set form of **Theorem 5 — universal scrambling bound**:
for $n \ge 2$ and $h \ge L_n$, $\mathcal{T}_{\mathrm{AS}}^h \subseteq
\mathcal{S}_{\mathrm{scr}}$. -/
theorem prodSet_almostSarymsakovClass_subset_scrambling {n h : ℕ}
    (hn : 2 ≤ n) (hh : universalHorizonBound n ≤ h) :
    prodSet (almostSarymsakovClass n) h ⊆ ScramblingStochasticClass n := by
  rintro M ⟨L, hlen, hL, rfl⟩
  exact ⟨list_prod_mem_rowStochastic fun A hA ↦
    almostSarymsakovClass_subset_rowStochastic n (hL A hA),
    thm_universal_horizon hn (hlen ▸ hh) hL⟩

/-- Positivity of the universal horizon bound: for $n \ge 2$, $1 \le L_n$. -/
theorem one_le_universalHorizonBound {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ universalHorizonBound n := by
  rw [universalHorizonBound_apply]
  exact Nat.mul_pos (by omega) (Nat.factorial_pos (n - 1))

/-- **Theorem 5 — scrambling horizon inequality** (`\label{thm:universal}`,
Equation (41)):
For $n \ge 2$, $h_{\mathrm{scr}}(\mathcal{T}_{\mathrm{AS}}) \le L_n$. -/
theorem scramblingHorizon_almostSarymsakovClass_le {n : ℕ} (hn : 2 ≤ n) :
    scramblingHorizon (almostSarymsakovClass n) ≤ universalHorizonBound n := by
  rw [scramblingHorizon_def]
  exact Nat.sInf_le ⟨one_le_universalHorizonBound hn,
    prodSet_almostSarymsakovClass_subset_scrambling hn le_rfl⟩

/-- Full statement of **Theorem 5 (Universal scrambling-horizon bound)**. -/
theorem thm_universal {n : ℕ} (hn : 2 ≤ n) :
    (∀ {m : ℕ}, 1 ≤ m → m ≤ n - 1 →
      ∀ {L : List (Matrix (Fin n) (Fin n) ℝ)}, Nat.factorial m ≤ L.length →
      (∀ P ∈ L, P ∈ almostSarymsakovTruncated n m) → IsScrambling L.prod) ∧
    (∀ {L : List (Matrix (Fin n) (Fin n) ℝ)}, universalHorizonBound n ≤ L.length →
      (∀ P ∈ L, P ∈ almostSarymsakovClass n) → IsScrambling L.prod) ∧
    scramblingHorizon (almostSarymsakovClass n) ≤ universalHorizonBound n :=
  ⟨fun hm1 hmn _ hlen hL ↦ thm_universal_truncated hn hm1 hmn hlen hL,
    fun hlen hL ↦ thm_universal_horizon hn hlen hL,
    scramblingHorizon_almostSarymsakovClass_le hn⟩

/-- **Theorem 4 — compact consensus property**:
For every $n \ge 1$, every compact subset $\mathcal{P} \subseteq \mathcal{T}_{\mathrm{AS}}$ is a
consensus set. -/
theorem isConsensusSet_of_isCompact_subset_almostSarymsakovClass {n : ℕ} [NeZero n]
    {PSet : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hPC : PSet ⊆ almostSarymsakovClass n) (hComp : IsCompact PSet) :
    IsConsensusSet PSet := by
  have hn1 : 1 ≤ n := Nat.pos_of_neZero n
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · refine ⟨hPC.trans (almostSarymsakovClass_subset_rowStochastic 1), fun P hP x₀ ↦ ⟨x₀ 0, ?_⟩⟩
    have hconst : ∀ k : ℕ, stateTrajectory P x₀ k = Function.const (Fin 1) (x₀ 0) := by
      intro k
      induction k with
      | zero =>
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp [Function.const_apply]
      | succ k ih =>
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hPk : P k ∈ rowStochastic ℝ (Fin 1) :=
          almostSarymsakovClass_subset_rowStochastic 1 (hPC (hP k))
        have hP00 : P k 0 0 = 1 := by
          simpa using sum_row_of_mem_rowStochastic hPk 0
        rw [stateTrajectory_succ, ih]
        simp [mulVec, dotProduct, hP00, Function.const_apply]
    simp_rw [hconst]
    exact tendsto_const_nhds
  · exact isConsensusSet_of_isCompact_of_prodSet_scrambling
      (one_le_universalHorizonBound hn2)
      (almostSarymsakovClass_subset_rowStochastic n)
      (prodSet_almostSarymsakovClass_subset_scrambling hn2 le_rfl)
      hPC hComp

/-- Compact-family contraction rate for $\mathcal{T}_{\mathrm{AS}}$ with $h = L_n$
(Section V, p. 5, l. 603, combining Lemma 4 and Theorem 5):
For $n \ge 2$ and every nonempty compact $\mathcal{P} \subseteq \mathcal{T}_{\mathrm{AS}}$,
$\theta_{\mathcal{P}, L_n} < 1$ and every switching sequence $P(k) \in \mathcal{P}$ satisfies
Equation (10) with $h = L_n$. -/
theorem compact_contraction_almostSarymsakovClass {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {PSet : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hPC : PSet ⊆ almostSarymsakovClass n) (hComp : IsCompact PSet) (hNe : PSet.Nonempty) :
    compactContractionCoeff PSet (universalHorizonBound n) < 1 ∧
      (∀ (P : ℕ → Matrix (Fin n) (Fin n) ℝ), (∀ k, P k ∈ PSet) →
        ∀ k : ℕ,
          dobrushinCoeff (backwardProd P k) ≤
            compactContractionCoeff PSet (universalHorizonBound n) ^
              (k / universalHorizonBound n) ∧
          ∀ x₀ : Fin n → ℝ,
            spanSeminorm (stateTrajectory P x₀ k) ≤
              compactContractionCoeff PSet (universalHorizonBound n) ^
                (k / universalHorizonBound n) * spanSeminorm x₀) :=
  lem_compact (one_le_universalHorizonBound hn) (almostSarymsakovClass_subset_rowStochastic n)
    (prodSet_almostSarymsakovClass_subset_scrambling hn le_rfl)
    hPC hComp hNe

/-- Full statement of **Theorem 4**:
$\mathcal{T}_{\mathrm{AS}}$ is a semigroup, every compact subset is a consensus set,
$\mathcal{T}_{\mathrm{AS}} = \mathcal{T}_0$ for $1 \le n \le 2$, and
$\mathcal{T}_0 \subsetneq \mathcal{T}_{\mathrm{AS}}$ for $n \ge 3$. -/
theorem thm_TASsemigroup {n : ℕ} [NeZero n] :
    IsMatrixSemigroup (almostSarymsakovClass n) ∧
    (∀ {PSet : Set (Matrix (Fin n) (Fin n) ℝ)},
      PSet ⊆ almostSarymsakovClass n → IsCompact PSet → IsConsensusSet PSet) ∧
    (n ≤ 2 → almostSarymsakovClass n = SarymsakovClass n) ∧
    (3 ≤ n → SarymsakovClass n ⊂ almostSarymsakovClass n) :=
  ⟨isMatrixSemigroup_almostSarymsakovClass n,
    fun hPC hComp ↦ isConsensusSet_of_isCompact_subset_almostSarymsakovClass hPC hComp,
    fun hn2 ↦ almostSarymsakovClass_eq_sarymsakovClass_of_le_two (Nat.pos_of_neZero n) hn2,
    fun hn3 ↦ sarymsakovClass_ssubset_almostSarymsakovClass_of_three_le hn3⟩

end Papers.arxiv_2609_05050
