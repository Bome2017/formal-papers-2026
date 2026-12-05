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
# Section IV: A Fixed-Core Block Semigroup

Formalizes Section IV (`A Fixed-Core Block Semigroup`) of `arXiv:2609.05050` (lines 271–444):

* **Lemma 5**: Every matrix in $\mathcal{T}_{\mathrm{B}}(r)$ is SIA, together
  with the graph-theoretic core-intersection and unique-terminal-class properties from the proof of
  Lemma 5.
* **Theorem 2**:
  For every fixed $r$, $\mathcal{T}_{\mathrm{B}}(r)$ is a matrix semigroup, every compact subset is
  a consensus set, and $\mathcal{T}_{\mathrm{B}}(r)$ is support-upward closed in $\mathcal{S}_n$.
* **Theorem 3**: Exact fixed-core scrambling horizon
  $h_{\mathrm{scr}}(\mathcal{T}_{\mathrm{B}}(r)) = h_{n, r} = \min\{r, n - 1\}$, proved via the
  lower-bidiagonal `GR` sharpness matrix $C_q \in \mathcal{T}_0$ (`sharpCoreMatrix`) and the
  fixed-core block sharpness matrix $P_{n, r} \in \mathcal{T}_{\mathrm{B}}(r)$
  (`sharpFixedCoreMatrix`), together with the compact-family contraction corollary.
* **Example 2**:
  Compact switched family $\mathcal{P}_{\mathrm{sw}} = \{P(\gamma) : 0 \le \gamma \le 1/2\} \subset
  \mathcal{T}_{\mathrm{B}}(2)$ lying completely outside the Sarymsakov class $\mathcal{T}_0$,
  with exact two-step product formula, exact two-step Dobrushin contraction coefficient
  $\delta(P(a)P(b)) = \max\{a, b, a/2 + b\} \le 3/4$, worst-case coefficient
  $\theta_{\mathcal{P}_{\mathrm{sw}}, 2} = 3/4$, and uniform consensus rate
  $\Delta(x(k)) \le (3/4)^{\lfloor k/2 \rfloor} \Delta(x(0))$.
* **Example 3**: Counterexample showing why
  rowwise allowability of $P_{21}$ is needed: two SIA matrices $P_0, Q_0 \in \mathcal{S}_3$ with
  `GR` leading $1 \times 1$ blocks whose product $P_0 Q_0$ has two disjoint terminal classes $\{1\}$
  and $\{2, 3\}$ and fails to be SIA.
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2609_05050

/-! ### 1. Lemma 5: SIA Property and Terminal-Class Uniqueness of $\mathcal{T}_{\mathrm{B}}(r)$ -/

/-- **Lemma 5**: Every matrix in $\mathcal{T}_{\mathrm{B}}(r)$ is SIA. -/
theorem lem_TBsia {n r : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ fixedCoreBlockClass n r) : IsSIA P :=
  isSIA_of_mem_fixedCoreBlockClass hP

/-- In the proof of **Lemma 5 (`\label{lem:TBsia}`, lines 288–289)**, every closed state set
$C \subseteq \mathcal{N}$ of $P \in \mathcal{T}_{\mathrm{B}}(r)$ intersects the first $r$ core
states (since row-allowability of $P_{21}$ sends every state into the core in one step). -/
theorem closedStateSet_inter_core_nonempty_of_mem_fixedCoreBlockClass {n r : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {C : Finset (Fin n)}
    (hP : P ∈ fixedCoreBlockClass n r) (hC : IsClosedStateSet P C) :
    ∃ i ∈ C, i.1 < r := by
  have ⟨_, ⟨hr1, hrn⟩, _, _⟩ := hP
  obtain ⟨⟨i₀, hi₀⟩, hCclosed⟩ := hC
  obtain ⟨a, ha⟩ := exists_core_col_pos_of_mem_fixedCoreBlockClass hr1 hrn hP i₀
  refine ⟨⟨a.1, Nat.lt_of_lt_of_le a.2 hrn⟩, ?_, a.2⟩
  exact hCclosed (mem_consequentSet_iff.mpr ⟨i₀, hi₀, ha⟩)

/-- For $P \in \mathcal{T}_{\mathrm{B}}(r)$ and any $P$-closed state set $C$, the intersection of
$C$ with the core $\{1, \ldots, r\}$ is a nonempty $P_{11}$-closed state set
(Proof of Lemma 5, lines 289–293). -/
theorem isClosedStateSet_leadingBlock_of_mem_fixedCoreBlockClass {n r : ℕ}
    (hrn : r ≤ n) {P : Matrix (Fin n) (Fin n) ℝ} {C : Finset (Fin n)}
    (hP : P ∈ fixedCoreBlockClass n r) (hC : IsClosedStateSet P C) :
    IsClosedStateSet (leadingBlock P r hrn)
      (Finset.univ.filter fun a : Fin r ↦ ⟨a.1, Nat.lt_of_lt_of_le a.2 hrn⟩ ∈ C) := by
  obtain ⟨i, hiC, hir⟩ := closedStateSet_inter_core_nonempty_of_mem_fixedCoreBlockClass hP hC
  refine ⟨⟨⟨i.1, hir⟩, by simp [hiC]⟩, ?_⟩
  intro b hb
  rw [mem_consequentSet_iff] at hb
  obtain ⟨a, ha, hab⟩ := hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact hC.2 (mem_consequentSet_iff.mpr
    ⟨⟨a.1, Nat.lt_of_lt_of_le a.2 hrn⟩, ha, by simpa [leadingBlock_apply] using hab⟩)

/-- In the proof of **Lemma 5 (`\label{lem:TBsia}`, lines 288–294)**, no two closed state sets (and
in particular no two terminal classes) of $P \in \mathcal{T}_{\mathrm{B}}(r)$ can be disjoint,
because their intersections $I, J$ with the core would satisfy $F_{P_{11}}(I) \subseteq I$ and
$F_{P_{11}}(J) \subseteq J$, contradicting the `GR` property of $P_{11}$. -/
theorem not_disjoint_isClosedStateSet_of_mem_fixedCoreBlockClass {n r : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {C₁ C₂ : Finset (Fin n)}
    (hP : P ∈ fixedCoreBlockClass n r)
    (hC₁ : IsClosedStateSet P C₁) (hC₂ : IsClosedStateSet P C₂) :
    ¬Disjoint C₁ C₂ := by
  intro hDisj
  have ⟨_, ⟨_, hrn⟩, hGR, _⟩ := hP
  let I : Finset (Fin r) :=
    Finset.univ.filter fun a : Fin r ↦ ⟨a.1, Nat.lt_of_lt_of_le a.2 hrn⟩ ∈ C₁
  let J : Finset (Fin r) :=
    Finset.univ.filter fun a : Fin r ↦ ⟨a.1, Nat.lt_of_lt_of_le a.2 hrn⟩ ∈ C₂
  have hI : IsClosedStateSet (leadingBlock P r hrn) I :=
    isClosedStateSet_leadingBlock_of_mem_fixedCoreBlockClass hrn hP hC₁
  have hJ : IsClosedStateSet (leadingBlock P r hrn) J :=
    isClosedStateSet_leadingBlock_of_mem_fixedCoreBlockClass hrn hP hC₂
  have hDisjIJ : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro a haI haJ
    simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and] at haI haJ
    exact Finset.disjoint_left.mp hDisj haI haJ
  have hDisjF : Disjoint (consequentSet (leadingBlock P r hrn) I)
      (consequentSet (leadingBlock P r hrn) J) :=
    hDisjIJ.mono hI.2 hJ.2
  have hlt := hGR.2 I J hDisjIJ hI.1 hJ.1 hDisjF
  have hle : (consequentSet (leadingBlock P r hrn) I ∪
      consequentSet (leadingBlock P r hrn) J).card ≤ (I ∪ J).card :=
    Finset.card_le_card (Finset.union_subset_union hI.2 hJ.2)
  exact lt_irrefl _ (hlt.trans_le hle)

/-- Consequently, any two terminal classes of $P \in \mathcal{T}_{\mathrm{B}}(r)$ cannot be
disjoint. -/
theorem not_disjoint_isTerminalClass_of_mem_fixedCoreBlockClass {n r : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {C₁ C₂ : Finset (Fin n)}
    (hP : P ∈ fixedCoreBlockClass n r)
    (hC₁ : IsTerminalClass P C₁) (hC₂ : IsTerminalClass P C₂) :
    ¬Disjoint C₁ C₂ :=
  not_disjoint_isClosedStateSet_of_mem_fixedCoreBlockClass hP hC₁.1 hC₂.1

/-! ### 2. Theorem 2: Semigroup Closure, Consensus, and Support-Upward Property -/

/-- **Theorem 2(1)**:
For every fixed $r$, the class $\mathcal{T}_{\mathrm{B}}(r)$ is a matrix semigroup. -/
theorem isMatrixSemigroup_fixedCoreBlockClass (n r : ℕ) :
    IsMatrixSemigroup (fixedCoreBlockClass n r) := by
  intro P Q hP hQ
  obtain ⟨hPstoch, ⟨hr1, hrn⟩, hPGR, hPRA⟩ := hP
  obtain ⟨hQstoch, hQGR, hQRA⟩ := (mem_fixedCoreBlockClass_iff hr1 hrn).mp hQ
  rw [mem_fixedCoreBlockClass_iff hr1 hrn]
  have hPQstoch : P * Q ∈ rowStochastic ℝ (Fin n) := Submonoid.mul_mem _ hPstoch hQstoch
  have hPnn : IsNonneg P := isNonneg_of_mem_rowStochastic hPstoch
  have hQnn : IsNonneg Q := isNonneg_of_mem_rowStochastic hQstoch
  have hPQnn : IsNonneg (P * Q) := isNonneg_of_mem_rowStochastic hPQstoch
  have hDom11 : SupportDominates (leadingBlock (P * Q) r hrn)
      (leadingBlock P r hrn * leadingBlock Q r hrn) :=
    supportDominates_leadingBlock_mul hPnn hQnn r hrn
  have hMulGR : IsGR (leadingBlock P r hrn * leadingBlock Q r hrn) := hPGR.mul hQGR
  have hLeadRA : IsRowAllowable (leadingBlock (P * Q) r hrn) :=
    isRowAllowable_of_supportDominates (fun _ _ ↦ hPQnn _ _) hMulGR.1 hDom11
  have hLeadGR : IsGR (leadingBlock (P * Q) r hrn) :=
    IsGR.of_supportDominates hLeadRA hDom11 hMulGR
  have hDom21 : SupportDominates (lowerLeftBlock (P * Q) r hrn)
      (lowerLeftBlock P r hrn * leadingBlock Q r hrn) := by
    rw [lowerLeftBlock_mul]
    exact supportDominates_add_left
      (isNonneg_mul (fun _ _ ↦ hPnn _ _) (fun _ _ ↦ hQnn _ _))
  have hLowRA : IsRowAllowable (lowerLeftBlock (P * Q) r hrn) :=
    isRowAllowable_of_supportDominates (fun _ _ ↦ hPQnn _ _)
      (isRowAllowable_mul hPRA hQGR.1) hDom21
  exact ⟨hPQstoch, hLeadGR, hLowRA⟩

/-- **Theorem 2(2)**:
Every compact subset $\mathcal{P} \subseteq \mathcal{T}_{\mathrm{B}}(r)$ is a consensus set. -/
theorem isConsensusSet_of_isCompact_subset_fixedCoreBlockClass {n r : ℕ}
    {PSet : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hSub : PSet ⊆ fixedCoreBlockClass n r) (hComp : IsCompact PSet) :
    IsConsensusSet PSet := by
  have hC : fixedCoreBlockClass n r ⊆
      (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    fun _ hP ↦ hP.1
  refine ⟨hSub.trans hC, fun P hP x₀ ↦ ?_⟩
  have hP0 : P 0 ∈ fixedCoreBlockClass n r := hSub (hP 0)
  obtain ⟨_, ⟨hr1, hrn⟩, _, _⟩ := hP0
  have : NeZero n := ⟨by omega⟩
  rcases eq_or_lt_of_le (by omega : 1 ≤ n) with rfl | hn2
  · have hScr1 : prodSet (fixedCoreBlockClass 1 r) 1 ⊆ ScramblingStochasticClass 1 := by
      rintro M ⟨L, hlen, hL, rfl⟩
      have hMstoch : L.prod ∈ rowStochastic ℝ (Fin 1) :=
        list_prod_mem_rowStochastic fun A hA ↦ (hL A hA).1
      refine ⟨hMstoch, isRowAllowable_of_mem_rowStochastic hMstoch, fun i j ↦ ?_⟩
      obtain ⟨k, hk⟩ := (isRowAllowable_of_mem_rowStochastic hMstoch).2 0
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi hj
      exact ⟨k, hk, hk⟩
    exact (isConsensusSet_of_isCompact_of_prodSet_scrambling
      le_rfl hC hScr1 hSub hComp).2 P hP x₀
  · have hh1 : 1 ≤ fixedCoreHorizon n r := by
      simp only [fixedCoreHorizon_apply, le_min_iff]
      omega
    exact (isConsensusSet_of_isCompact_of_prodSet_scrambling hh1 hC
      (prodSet_fixedCoreBlockClass_subset_scrambling hn2 hr1 hrn) hSub hComp).2 P hP x₀

/-- **Theorem 2(3)**:
$\mathcal{T}_{\mathrm{B}}(r)$ is support-upward closed in $\mathcal{S}_n$: if
$P \in \mathcal{T}_{\mathrm{B}}(r)$ and $Q \in \mathcal{S}_n$ satisfies $Q \succeq P$, then
$Q \in \mathcal{T}_{\mathrm{B}}(r)$. -/
theorem supportUpward_fixedCoreBlockClass {n r : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ fixedCoreBlockClass n r) (hQ : Q ∈ rowStochastic ℝ (Fin n))
    (hQP : SupportDominates Q P) : Q ∈ fixedCoreBlockClass n r := by
  obtain ⟨_, ⟨hr1, hrn⟩, hPGR, hPRA⟩ := hP
  rw [mem_fixedCoreBlockClass_iff hr1 hrn]
  have hQnn : IsNonneg Q := isNonneg_of_mem_rowStochastic hQ
  have hDom11 : SupportDominates (leadingBlock Q r hrn) (leadingBlock P r hrn) := by
    rw [supportDominates_iff]
    intro i j hij
    exact supportDominates_iff.mp hQP _ _ hij
  have hDom21 : SupportDominates (lowerLeftBlock Q r hrn) (lowerLeftBlock P r hrn) := by
    rw [supportDominates_iff]
    intro i j hij
    exact supportDominates_iff.mp hQP _ _ hij
  have hQ11RA : IsRowAllowable (leadingBlock Q r hrn) :=
    isRowAllowable_of_supportDominates (fun _ _ ↦ hQnn _ _) hPGR.1 hDom11
  have hQ21RA : IsRowAllowable (lowerLeftBlock Q r hrn) :=
    isRowAllowable_of_supportDominates (fun _ _ ↦ hQnn _ _) hPRA hDom21
  exact ⟨hQ, IsGR.of_supportDominates hQ11RA hDom11 hPGR, hQ21RA⟩

/-- **Theorem 2**:
Combined statement that for every fixed $r$, $\mathcal{T}_{\mathrm{B}}(r)$ is a semigroup, every
compact subset is a consensus set, and $\mathcal{T}_{\mathrm{B}}(r)$ is support-upward closed in
$\mathcal{S}_n$. -/
theorem thm_TBclosure (n r : ℕ) :
    IsMatrixSemigroup (fixedCoreBlockClass n r) ∧
      (∀ PSet : Set (Matrix (Fin n) (Fin n) ℝ),
        PSet ⊆ fixedCoreBlockClass n r → IsCompact PSet → IsConsensusSet PSet) ∧
      (∀ ⦃P Q : Matrix (Fin n) (Fin n) ℝ⦄,
        P ∈ fixedCoreBlockClass n r → Q ∈ rowStochastic ℝ (Fin n) →
        SupportDominates Q P → Q ∈ fixedCoreBlockClass n r) :=
  ⟨isMatrixSemigroup_fixedCoreBlockClass n r,
    fun _ hSub hComp ↦ isConsensusSet_of_isCompact_subset_fixedCoreBlockClass hSub hComp,
    fun _ _ hP hQ hQP ↦ supportUpward_fixedCoreBlockClass hP hQ hQP⟩

/-! ### 3. Theorem 3: Exact Fixed-Core Scrambling Horizon -/

/-- The lower-bidiagonal Sarymsakov sharpness matrix $C_q \in \mathcal{S}_q$ defined by
$e_1^{\mathsf{T}} C_q = e_1^{\mathsf{T}}$ and
$e_i^{\mathsf{T}} C_q = \frac{1}{2}(e_{i-1}^{\mathsf{T}} + e_i^{\mathsf{T}})$ for $2 \le i \le q$
(Proof of Theorem 3, Equation (23)). -/
noncomputable def sharpCoreMatrix (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then
      if j.1 = 0 then 1 else 0
    else
      (if j.1 = i.1 - 1 then (1 / 2 : ℝ) else 0) +
        (if j.1 = i.1 then (1 / 2 : ℝ) else 0)

/-- Definitional equation for `sharpCoreMatrix`. -/
theorem sharpCoreMatrix_def (q : ℕ) :
    sharpCoreMatrix q =
      Matrix.of fun i j ↦
        if i.1 = 0 then
          if j.1 = 0 then 1 else 0
        else
          (if j.1 = i.1 - 1 then (1 / 2 : ℝ) else 0) +
            (if j.1 = i.1 then (1 / 2 : ℝ) else 0) := by rfl

/-- Entrywise evaluation of `sharpCoreMatrix`. -/
@[simp]
theorem sharpCoreMatrix_apply (q : ℕ) (i j : Fin q) :
    sharpCoreMatrix q i j =
      if i.1 = 0 then
        if j.1 = 0 then 1 else 0
      else
        (if j.1 = i.1 - 1 then (1 / 2 : ℝ) else 0) +
          (if j.1 = i.1 then (1 / 2 : ℝ) else 0) := by rfl

/-- The sharpness matrix $C_q$ is row-stochastic (`sharpCoreMatrix q ∈ rowStochastic ℝ (Fin q)`). -/
theorem sharpCoreMatrix_mem_rowStochastic (q : ℕ) :
    sharpCoreMatrix q ∈ rowStochastic ℝ (Fin q) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [sharpCoreMatrix_apply]
    split_ifs <;> norm_num
  · simp only [sharpCoreMatrix_apply]
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceIte]
      have h0 : ∀ j : Fin q, (if j.1 = 0 then (1 : ℝ) else 0) = if j = i then 1 else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext (by omega))
          simp [hj, hj0]
      simp_rw [h0]
      simp
    · simp only [hi, ↓reduceIte, Finset.sum_add_distrib]
      let i' : Fin q := ⟨i.1 - 1, by omega⟩
      have h1 : ∀ j : Fin q,
          (if j.1 = i.1 - 1 then (1 / 2 : ℝ) else 0) = if j = i' then 1 / 2 else 0 := by
        intro j
        by_cases hj : j = i'
        · subst hj; simp [i']
        · have hne : j.1 ≠ i.1 - 1 := fun h ↦ hj (Fin.ext h)
          simp [hj, hne]
      have h2 : ∀ j : Fin q,
          (if j.1 = i.1 then (1 / 2 : ℝ) else 0) = if j = i then 1 / 2 else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj; simp
        · have hne : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
          simp [hj, hne]
      simp_rw [h1, h2]
      simp
      norm_num

/-- Characterization of the positive entries of $C_q$: $(C_q)_{ij} > 0$ iff $j = i$ or
($i \ge 1$ and $j = i - 1$). -/
theorem sharpCoreMatrix_pos_iff {q : ℕ} {i j : Fin q} :
    0 < sharpCoreMatrix q i j ↔ j = i ∨ (1 ≤ i.1 ∧ j.1 = i.1 - 1) := by
  simp only [sharpCoreMatrix_apply]
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte]
    have hji : j.1 = 0 ↔ j = i :=
      ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; exact hi⟩
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte, zero_lt_one, true_iff]
      exact Or.inl (hji.mp hj)
    · simp only [hj, ↓reduceIte, lt_irrefl, false_iff]
      rintro (rfl | ⟨hi1, _⟩)
      · exact hj hi
      · omega
  · have hi1 : 1 ≤ i.1 := by omega
    simp only [hi, ↓reduceIte, hi1, true_and]
    have hji : j = i ↔ j.1 = i.1 := ⟨fun h ↦ by subst h; rfl, Fin.ext⟩
    rw [hji]
    by_cases hpred : j.1 = i.1 - 1
    · have hne : i.1 - 1 ≠ i.1 := by omega
      simp [hpred, hne]
    · by_cases heq : j.1 = i.1
      · have hne : i.1 ≠ i.1 - 1 := by omega
        simp [heq, hne]
      · simp [hpred, heq]

/-- Consequent set formula $F_{C_q}(I) = I \cup \{i - 1 : i \in I, i \ge 2\}$
(Proof of Theorem 3, line 356). -/
theorem mem_consequentSet_sharpCoreMatrix_iff {q : ℕ} {I : Finset (Fin q)} {j : Fin q} :
    j ∈ consequentSet (sharpCoreMatrix q) I ↔
      j ∈ I ∨ ∃ i ∈ I, 1 ≤ i.1 ∧ j.1 = i.1 - 1 := by
  rw [mem_consequentSet_iff]
  simp only [sharpCoreMatrix_pos_iff]
  constructor
  · rintro ⟨i, hi, rfl | ⟨hi1, hj⟩⟩
    · exact Or.inl hi
    · exact Or.inr ⟨i, hi, hi1, hj⟩
  · rintro (hj | ⟨i, hi, hi1, hj⟩)
    · exact ⟨j, hj, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr ⟨hi1, hj⟩⟩

private lemma subset_consequentSet_sharpCoreMatrix {q : ℕ} (I : Finset (Fin q)) :
    I ⊆ consequentSet (sharpCoreMatrix q) I :=
  fun _ hj ↦ mem_consequentSet_sharpCoreMatrix_iff.mpr (Or.inl hj)

private lemma zero_mem_of_consequentSet_sharpCoreMatrix_card_le {q : ℕ}
    {I : Finset (Fin q)} (hI : I.Nonempty)
    (hcard : (consequentSet (sharpCoreMatrix q) I).card ≤ I.card) :
    ∃ hq : 0 < q, (⟨0, hq⟩ : Fin q) ∈ I := by
  have heq : consequentSet (sharpCoreMatrix q) I = I :=
    (Finset.eq_of_subset_of_card_le (subset_consequentSet_sharpCoreMatrix I) hcard).symm
  obtain ⟨i₀, hi₀⟩ := hI
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.2
  refine ⟨hq, ?_⟩
  have hdown : ∀ (k : ℕ) (hk : k < q), (⟨k, hk⟩ : Fin q) ∈ I → (⟨0, hq⟩ : Fin q) ∈ I := by
    intro k
    induction k with
    | zero => intro _ h0; exact h0
    | succ k ih =>
      intro hk hmem
      have hpred : (⟨k, by omega⟩ : Fin q) ∈ consequentSet (sharpCoreMatrix q) I :=
        mem_consequentSet_sharpCoreMatrix_iff.mpr
          (Or.inr ⟨⟨k + 1, hk⟩, hmem, Nat.succ_pos k, rfl⟩)
      rw [heq] at hpred
      exact ih (by omega) hpred
  exact hdown i₀.1 i₀.2 hi₀

/-- The sharpness matrix $C_q$ has the `GR` property (Proof of Theorem 3, lines 354–358). -/
theorem isGR_sharpCoreMatrix (q : ℕ) : IsGR (sharpCoreMatrix q) := by
  refine ⟨isRowAllowable_of_mem_rowStochastic (sharpCoreMatrix_mem_rowStochastic q),
    fun I J hIJ hI hJ hDisj ↦ ?_⟩
  rw [Finset.card_union_of_disjoint hIJ, Finset.card_union_of_disjoint hDisj]
  have hleI : I.card ≤ (consequentSet (sharpCoreMatrix q) I).card :=
    Finset.card_le_card (subset_consequentSet_sharpCoreMatrix I)
  have hleJ : J.card ≤ (consequentSet (sharpCoreMatrix q) J).card :=
    Finset.card_le_card (subset_consequentSet_sharpCoreMatrix J)
  by_contra hnotlt
  push Not at hnotlt
  obtain ⟨hq, h0I⟩ :=
    zero_mem_of_consequentSet_sharpCoreMatrix_card_le hI (by omega)
  obtain ⟨_, h0J⟩ :=
    zero_mem_of_consequentSet_sharpCoreMatrix_card_le hJ (by omega)
  exact Finset.disjoint_left.mp hIJ h0I h0J

/-- The sharpness matrix $C_q$ belongs to the Sarymsakov class $\mathcal{T}_0$ for every $q$. -/
theorem sharpCoreMatrix_mem_sarymsakovClass (q : ℕ) :
    sharpCoreMatrix q ∈ SarymsakovClass q :=
  ⟨sharpCoreMatrix_mem_rowStochastic q, isGR_sharpCoreMatrix q⟩

/-- Support propagation bound for powers of $C_q$: if $(C_q^k)_{ij} > 0$, then
$j \le i \le j + k$ (Proof of Theorem 3, line 370). -/
theorem sharpCoreMatrix_pow_pos_bounds {q : ℕ} :
    ∀ {k : ℕ} {i j : Fin q}, 0 < (sharpCoreMatrix q ^ k) i j →
      j.1 ≤ i.1 ∧ i.1 ≤ j.1 + k
  | 0, i, j, hpos => by
    by_cases hij : i = j
    · subst hij; exact ⟨le_rfl, le_rfl⟩
    · simp [hij] at hpos
  | k + 1, i, j, hpos => by
    have hnn : IsNonneg (sharpCoreMatrix q) :=
      isNonneg_of_mem_rowStochastic (sharpCoreMatrix_mem_rowStochastic q)
    rw [pow_succ] at hpos
    obtain ⟨m, him, hmj⟩ :=
      (mul_pos_iff_of_isNonneg (isNonneg_pow hnn k) hnn i j).mp hpos
    obtain ⟨hmi, himk⟩ := sharpCoreMatrix_pow_pos_bounds him
    rcases sharpCoreMatrix_pos_iff.mp hmj with rfl | ⟨_, hjm⟩
    · exact ⟨hmi, by omega⟩
    · exact ⟨by omega, by omega⟩

/-- For $q \ge 3$ and $k \le q - 2$, $C_q^k$ is not scrambling because row $0$ is supported on
$\{0\}$ while row $q - 1$ is supported on $\{j : j \ge q - 1 - k\} \subseteq \{1, \ldots, q - 1\}$
(Proof of Theorem 3, line 370). -/
theorem not_isScrambling_sharpCoreMatrix_pow {q k : ℕ} (hq : 3 ≤ q) (hk : k ≤ q - 2) :
    ¬IsScrambling (sharpCoreMatrix q ^ k) := by
  rintro ⟨_, hscr⟩
  obtain ⟨j, hj0, hjlast⟩ := hscr ⟨0, by omega⟩ ⟨q - 1, by omega⟩
  have h1 := sharpCoreMatrix_pow_pos_bounds hj0
  have h2 := sharpCoreMatrix_pow_pos_bounds hjlast
  dsimp at h1 h2
  omega

/-- The fixed-core block sharpness matrix $P_{n, r} \in \mathcal{S}_n$ with leading $r \times r$
block $C_r$, lower-left block $\mathbf{1}_{n-r} e_r^{\mathsf{T}}$, and zero right blocks
(Proof of Theorem 3, Equation (24)). -/
noncomputable def sharpFixedCoreMatrix (n r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < r then
      if j.1 < r then
        if i.1 = 0 then
          if j.1 = 0 then 1 else 0
        else
          (if j.1 = i.1 - 1 then (1 / 2 : ℝ) else 0) +
            (if j.1 = i.1 then (1 / 2 : ℝ) else 0)
      else 0
    else
      if j.1 = r - 1 then 1 else 0

/-- Definitional equation for `sharpFixedCoreMatrix`. -/
theorem sharpFixedCoreMatrix_def (n r : ℕ) :
    sharpFixedCoreMatrix n r =
      Matrix.of fun i j ↦
        if i.1 < r then
          if j.1 < r then
            if i.1 = 0 then
              if j.1 = 0 then 1 else 0
            else
              (if j.1 = i.1 - 1 then (1 / 2 : ℝ) else 0) +
                (if j.1 = i.1 then (1 / 2 : ℝ) else 0)
          else 0
        else
          if j.1 = r - 1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `sharpFixedCoreMatrix`. -/
@[simp]
theorem sharpFixedCoreMatrix_apply (n r : ℕ) (i j : Fin n) :
    sharpFixedCoreMatrix n r i j =
      if i.1 < r then
        if j.1 < r then
          if i.1 = 0 then
            if j.1 = 0 then 1 else 0
          else
            (if j.1 = i.1 - 1 then (1 / 2 : ℝ) else 0) +
              (if j.1 = i.1 then (1 / 2 : ℝ) else 0)
        else 0
      else
        if j.1 = r - 1 then 1 else 0 := by rfl

/-- The leading $r \times r$ block of `sharpFixedCoreMatrix n r` ($r \le n$) is `sharpCoreMatrix r`.
-/
@[simp]
theorem leadingBlock_sharpFixedCoreMatrix {n r : ℕ} (hrn : r ≤ n) :
    leadingBlock (sharpFixedCoreMatrix n r) r hrn = sharpCoreMatrix r := by
  ext i j
  simp [leadingBlock_apply, sharpFixedCoreMatrix_apply, sharpCoreMatrix_apply, i.2, j.2]

private def blockSplitEquiv {n r : ℕ} (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n where
  toFun s := match s with
    | Sum.inl k => ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩
    | Sum.inr k => ⟨r + k.1, by omega⟩
  invFun k := if h : k.1 < r then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - r, by omega⟩
  left_inv s := by
    rcases s with k | k
    · simp [k.2]
    · dsimp
      split_ifs with h
      · omega
      · congr 1; ext; simp
  right_inv k := by
    by_cases h : k.1 < r
    · simp [h]
    · ext; simp [h]; omega

/-- For $1 \le r \le n$, `sharpFixedCoreMatrix n r` belongs to $\mathcal{T}_{\mathrm{B}}(r)$
(Equation (24)). -/
theorem sharpFixedCoreMatrix_mem_fixedCoreBlockClass {n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    sharpFixedCoreMatrix n r ∈ fixedCoreBlockClass n r := by
  rw [mem_fixedCoreBlockClass_iff hr1 hrn, leadingBlock_sharpFixedCoreMatrix hrn]
  have hStoch : sharpFixedCoreMatrix n r ∈ rowStochastic ℝ (Fin n) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [sharpFixedCoreMatrix_apply]
      split_ifs <;> norm_num
    · by_cases hi : i.1 < r
      · rw [← (blockSplitEquiv hrn).sum_comp, Fintype.sum_sum_type]
        have hright : ∑ x : Fin (n - r),
            sharpFixedCoreMatrix n r i (blockSplitEquiv hrn (Sum.inr x)) = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hnr : ¬(r + x.1 < r) := by omega
          simp [blockSplitEquiv, sharpFixedCoreMatrix_apply, hi, hnr]
        have hleft : ∑ x : Fin r,
            sharpFixedCoreMatrix n r i (blockSplitEquiv hrn (Sum.inl x)) =
              ∑ x : Fin r, sharpCoreMatrix r ⟨i.1, hi⟩ x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [blockSplitEquiv, sharpFixedCoreMatrix_apply, sharpCoreMatrix_apply, hi, x.2]
        rw [hleft, hright, add_zero]
        exact sum_row_of_mem_rowStochastic (sharpCoreMatrix_mem_rowStochastic r) ⟨i.1, hi⟩
      · simp only [sharpFixedCoreMatrix_apply, hi, ↓reduceIte]
        let j₀ : Fin n := ⟨r - 1, by omega⟩
        have h0 : ∀ j : Fin n,
            (if j.1 = r - 1 then (1 : ℝ) else 0) = if j = j₀ then 1 else 0 := by
          intro j
          by_cases hj : j = j₀
          · subst hj; simp [j₀]
          · have hne : j.1 ≠ r - 1 := fun h ↦ hj (Fin.ext h)
            simp [hj, hne]
        simp_rw [h0]
        simp
  have hLowRA : IsRowAllowable (lowerLeftBlock (sharpFixedCoreMatrix n r) r hrn) := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ⟨⟨r - 1, by omega⟩, ?_⟩⟩
    · have hnr : ¬(r + i.1 < r) := by omega
      simp only [lowerLeftBlock_apply, sharpFixedCoreMatrix_apply, hnr, ↓reduceIte]
      split_ifs <;> norm_num
    · have hnr : ¬(r + i.1 < r) := by omega
      simp [lowerLeftBlock_apply, sharpFixedCoreMatrix_apply, hnr]
  exact ⟨hStoch, isGR_sharpCoreMatrix r, hLowRA⟩

private lemma sharpFixedCoreMatrix_pos_bounds {n r : ℕ} (hr1 : 1 ≤ r)
    {i j : Fin n} (hpos : 0 < sharpFixedCoreMatrix n r i j) :
    (i.1 < r → j.1 ≤ i.1 ∧ i.1 ≤ j.1 + 1) ∧
      (r ≤ i.1 → j.1 < r ∧ r ≤ j.1 + 1) := by
  by_cases hi : i.1 < r
  · refine ⟨fun _ ↦ ?_, fun hge ↦ False.elim (by omega)⟩
    by_cases hj : j.1 < r
    · have hC : 0 < sharpCoreMatrix r ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
        simpa [sharpFixedCoreMatrix_apply, sharpCoreMatrix_apply, hi, hj] using hpos
      rcases sharpCoreMatrix_pos_iff.mp hC with heq | ⟨_, hpred⟩
      · have hval : j.1 = i.1 := Fin.mk.inj heq
        omega
      · dsimp at hpred
        omega
    · simp [sharpFixedCoreMatrix_apply, hi, hj] at hpos
  · refine ⟨fun hlt ↦ False.elim (hi hlt), fun _ ↦ ?_⟩
    simp only [sharpFixedCoreMatrix_apply, hi, ↓reduceIte] at hpos
    by_cases hj : j.1 = r - 1
    · omega
    · simp [hj] at hpos

/-- Support propagation bound for positive powers of $P_{n, r}$: for $k \ge 1$, if
$(P_{n, r}^k)_{ij} > 0$, then:
* for core rows $i < r$: $j \le i$ and $i \le j + k$;
* for non-core rows $i \ge r$: $j < r$ and $r \le j + k$
(Proof of Theorem 3, lines 369–370). -/
theorem sharpFixedCoreMatrix_pow_pos_bounds {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {i j : Fin n},
      0 < (sharpFixedCoreMatrix n r ^ k) i j →
        (i.1 < r → j.1 ≤ i.1 ∧ i.1 ≤ j.1 + k) ∧
          (r ≤ i.1 → j.1 < r ∧ r ≤ j.1 + k) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    intro i j hpos
    simpa using sharpFixedCoreMatrix_pos_bounds hr1 (by simpa using hpos)
  | succ m ih =>
    intro i j hpos
    have hnn : IsNonneg (sharpFixedCoreMatrix n r) :=
      isNonneg_of_mem_rowStochastic
        (sharpFixedCoreMatrix_mem_fixedCoreBlockClass hr1 hrn).1
    rw [pow_succ] at hpos
    obtain ⟨u, hiu, huj⟩ :=
      (mul_pos_iff_of_isNonneg (isNonneg_pow hnn (m + 1)) hnn i j).mp hpos
    have h1 := ih (Nat.le_add_left 1 m) hiu
    have h2 := sharpFixedCoreMatrix_pos_bounds hr1 huj
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · obtain ⟨hui, hium⟩ := h1.1 hi
      obtain ⟨hju, huj1⟩ := h2.1 (Nat.lt_of_le_of_lt hui hi)
      omega
    · obtain ⟨hur, hrum⟩ := h1.2 hi
      obtain ⟨hju, huj1⟩ := h2.1 hur
      omega

/-- For $2 \le r < n$ and $1 \le k \le r - 1$, $P_{n, r}^k$ is not scrambling because row $0$ is
supported on $\{0\}$ whereas row $n - 1$ is supported on $\{j : r - k \le j < r\} \subseteq
\{1, \ldots, r - 1\}$ (Proof of Theorem 3, lines 369–370). -/
theorem not_isScrambling_sharpFixedCoreMatrix_pow {n r k : ℕ}
    (hr2 : 2 ≤ r) (hrlt : r < n) (hk1 : 1 ≤ k) (hkr : k ≤ r - 1) :
    ¬IsScrambling (sharpFixedCoreMatrix n r ^ k) := by
  rintro ⟨_, hscr⟩
  obtain ⟨j, hj0, hjlast⟩ := hscr ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  have h0 := (sharpFixedCoreMatrix_pow_pos_bounds (by omega) (by omega) hk1 hj0).1
    (by dsimp; omega)
  have h1 := (sharpFixedCoreMatrix_pow_pos_bounds (by omega) (by omega) hk1 hjlast).2
    (by dsimp; omega)
  dsimp at h0 h1
  omega

/-- No positive horizon $1 \le k < h_{n, r} = \min\{r, n - 1\}$ can make every $k$-factor product
from $\mathcal{T}_{\mathrm{B}}(r)$ scrambling (Minimality in Proof of Theorem 3, lines 347–370). -/
theorem not_prodSet_fixedCoreBlockClass_subset_scrambling_of_lt {n r k : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ n) (hk1 : 1 ≤ k) (hklt : k < fixedCoreHorizon n r) :
    ¬(prodSet (fixedCoreBlockClass n r) k ⊆ ScramblingStochasticClass n) := by
  rw [fixedCoreHorizon_apply, lt_min_iff] at hklt
  intro hSub
  by_cases hrlt : r < n
  · have hP : sharpFixedCoreMatrix n r ∈ fixedCoreBlockClass n r :=
      sharpFixedCoreMatrix_mem_fixedCoreBlockClass hr1 hrn
    have hmem : sharpFixedCoreMatrix n r ^ k ∈ prodSet (fixedCoreBlockClass n r) k := by
      refine ⟨List.replicate k (sharpFixedCoreMatrix n r), List.length_replicate, ?_,
        List.prod_replicate k (sharpFixedCoreMatrix n r)⟩
      intro Q hQ
      exact (List.eq_of_mem_replicate hQ) ▸ hP
    exact not_isScrambling_sharpFixedCoreMatrix_pow (by omega) hrlt hk1 (by omega) (hSub hmem).2
  · have hreq : r = n := by omega
    subst hreq
    have hC : sharpCoreMatrix r ∈ fixedCoreBlockClass r r := by
      rw [fixedCoreBlockClass_self hr1]
      exact sharpCoreMatrix_mem_sarymsakovClass r
    have hmem : sharpCoreMatrix r ^ k ∈ prodSet (fixedCoreBlockClass r r) k := by
      refine ⟨List.replicate k (sharpCoreMatrix r), List.length_replicate, ?_,
        List.prod_replicate k (sharpCoreMatrix r)⟩
      intro Q hQ
      exact (List.eq_of_mem_replicate hQ) ▸ hC
    exact not_isScrambling_sharpCoreMatrix_pow (by omega) (by omega) (hSub hmem).2

/-- **Theorem 3 (Least scrambling horizon property)**:
For $n \ge 2$ and $1 \le r \le n$, $h_{n, r} = \min\{r, n - 1\}$ is the least integer $h \ge 1$
such that $\mathcal{T}_{\mathrm{B}}(r)^h \subseteq \mathcal{S}_{\mathrm{scr}}$. -/
theorem isLeast_fixedCoreHorizon {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    IsLeast {h : ℕ | 1 ≤ h ∧ prodSet (fixedCoreBlockClass n r) h ⊆ ScramblingStochasticClass n}
      (fixedCoreHorizon n r) := by
  refine ⟨⟨by simp [fixedCoreHorizon_apply]; omega,
    prodSet_fixedCoreBlockClass_subset_scrambling hn hr1 hrn⟩, ?_⟩
  rintro h ⟨hh1, hSub⟩
  by_contra hnotle
  exact not_prodSet_fixedCoreBlockClass_subset_scrambling_of_lt hr1 hrn hh1
    (lt_of_not_ge hnotle) hSub

/-- **Theorem 3 (Exact fixed-core scrambling horizon)** (`\label{thm:TBhorizon}`,
Equation (23)):
For $n \ge 2$ and $1 \le r \le n$,
$h_{\mathrm{scr}}(\mathcal{T}_{\mathrm{B}}(r)) = h_{n, r} = \min\{r, n - 1\}$. -/
theorem scramblingHorizon_fixedCoreBlockClass {n r : ℕ}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    scramblingHorizon (fixedCoreBlockClass n r) = fixedCoreHorizon n r := by
  rw [scramblingHorizon_def]
  exact (isLeast_fixedCoreHorizon hn hr1 hrn).csInf_eq

/-- Full statement of **Theorem 3**:
Exact scrambling horizon $h_{\mathrm{scr}}(\mathcal{T}_{\mathrm{B}}(r)) = h_{n, r}$ and the
resulting compact-family contraction estimate with $h = h_{n, r}$. -/
theorem thm_TBhorizon {n r : ℕ} [NeZero n] (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    scramblingHorizon (fixedCoreBlockClass n r) = fixedCoreHorizon n r ∧
      ∀ (PSet : Set (Matrix (Fin n) (Fin n) ℝ)),
        PSet ⊆ fixedCoreBlockClass n r → IsCompact PSet → PSet.Nonempty →
          compactContractionCoeff PSet (fixedCoreHorizon n r) < 1 ∧
            (∀ (P : ℕ → Matrix (Fin n) (Fin n) ℝ), (∀ k, P k ∈ PSet) →
              ∀ k : ℕ,
                dobrushinCoeff (backwardProd P k) ≤
                  compactContractionCoeff PSet (fixedCoreHorizon n r) ^
                    (k / fixedCoreHorizon n r) ∧
                ∀ x₀ : Fin n → ℝ,
                  spanSeminorm (stateTrajectory P x₀ k) ≤
                    compactContractionCoeff PSet (fixedCoreHorizon n r) ^
                      (k / fixedCoreHorizon n r) * spanSeminorm x₀) := by
  refine ⟨scramblingHorizon_fixedCoreBlockClass hn hr1 hrn, fun PSet hSub hComp hNe ↦ ?_⟩
  have hC : fixedCoreBlockClass n r ⊆
      (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    fun _ hP ↦ hP.1
  have hh1 : 1 ≤ fixedCoreHorizon n r := by simp only [fixedCoreHorizon_apply, le_min_iff]; omega
  exact lem_compact hh1 hC
    (prodSet_fixedCoreBlockClass_subset_scrambling hn hr1 hrn) hSub hComp hNe

/-! ### 4. Example 2: A Compact Switched Family Outside the Sarymsakov Class -/

/-- The $4 \times 4$ parameterized matrix $P(\gamma)$ of **Example 2**
(`\label{ex:switchedfamily}`, Equation (25)). -/
noncomputable def switchedMatrix (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 0, 0, 1 / 2;
     1 / 2, 0, γ, 1 / 2 - γ;
     0, 1, 0, 0;
     1 / 2, 0, 0, 1 / 2]

/-- Definitional equation for `switchedMatrix`. -/
theorem switchedMatrix_def (γ : ℝ) :
    switchedMatrix γ =
      !![1 / 2, 0, 0, 1 / 2;
         1 / 2, 0, γ, 1 / 2 - γ;
         0, 1, 0, 0;
         1 / 2, 0, 0, 1 / 2] := by rfl

/-- The compact switched family $\mathcal{P}_{\mathrm{sw}} = \{P(\gamma) : 0 \le \gamma \le 1/2\}$
of **Example 2** (`\label{ex:switchedfamily}`, lines 379–390). -/
noncomputable def switchedFamily : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  switchedMatrix '' Set.Icc (0 : ℝ) (1 / 2)

/-- Definitional equation for `switchedFamily`. -/
theorem switchedFamily_def :
    switchedFamily = switchedMatrix '' Set.Icc (0 : ℝ) (1 / 2) := by rfl

/-- Membership in `switchedFamily`. -/
@[simp]
theorem mem_switchedFamily_iff {P : Matrix (Fin 4) (Fin 4) ℝ} :
    P ∈ switchedFamily ↔ ∃ γ ∈ Set.Icc (0 : ℝ) (1 / 2), switchedMatrix γ = P := by rfl

/-- For $\gamma \in [0, 1/2]$, $P(\gamma)$ is row-stochastic. -/
theorem switchedMatrix_mem_rowStochastic {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    switchedMatrix γ ∈ rowStochastic ℝ (Fin 4) := by
  rcases hγ with ⟨hγ0, hγ1⟩
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [switchedMatrix_def] <;> linarith
  · fin_cases i <;> simp [switchedMatrix_def, Fin.sum_univ_four] <;> ring

/-- For every $\gamma \in [0, 1/2]$, $P(\gamma) \in \mathcal{T}_{\mathrm{B}}(2)$
(Example 2, lines 390–394). -/
theorem switchedMatrix_mem_fixedCoreBlockClass {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    switchedMatrix γ ∈ fixedCoreBlockClass 4 2 := by
  rw [mem_fixedCoreBlockClass_iff (by decide) (by decide)]
  have hStoch := switchedMatrix_mem_rowStochastic hγ
  have hScr11 : IsScrambling (leadingBlock (switchedMatrix γ) 2 (by decide)) := by
    refine ⟨⟨fun i j ↦ ?_, fun i ↦ ⟨0, ?_⟩⟩, fun i j ↦ ⟨0, ?_, ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> simp [leadingBlock_apply, switchedMatrix_def]
    · fin_cases i <;> simp [leadingBlock_apply, switchedMatrix_def]
    · fin_cases i <;> simp [leadingBlock_apply, switchedMatrix_def]
    · fin_cases j <;> simp [leadingBlock_apply, switchedMatrix_def]
  have hRA21 : IsRowAllowable (lowerLeftBlock (switchedMatrix γ) 2 (by decide)) := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [lowerLeftBlock_apply, switchedMatrix_def]
    · fin_cases i
      · exact ⟨1, by simp [lowerLeftBlock_apply, switchedMatrix_def]⟩
      · exact ⟨0, by simp [lowerLeftBlock_apply, switchedMatrix_def]⟩
  exact ⟨hStoch, isGR_of_isScrambling hScr11, hRA21⟩

/-- The switched family satisfies $\mathcal{P}_{\mathrm{sw}} \subseteq \mathcal{T}_{\mathrm{B}}(2)$
(Example 2, line 394). -/
theorem switchedFamily_subset_fixedCoreBlockClass :
    switchedFamily ⊆ fixedCoreBlockClass 4 2 := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact switchedMatrix_mem_fixedCoreBlockClass hγ

/-- For $I = \{2\}$ and $J = \{0, 3\}$ (0-indexed states corresponding to $\{3\}$ and $\{1, 4\}$
in Example 2, lines 394–399), $F_{P(\gamma)}(I) = \{1\}$ and $F_{P(\gamma)}(J) = \{0, 3\}$, so
$P(\gamma) \notin \mathcal{T}_0$ for every $\gamma \in \mathbb{R}$. -/
theorem switchedMatrix_not_mem_sarymsakovClass (γ : ℝ) :
    switchedMatrix γ ∉ SarymsakovClass 4 := by
  rintro ⟨_, _, hGR⟩
  let I : Finset (Fin 4) := {2}
  let J : Finset (Fin 4) := {0, 3}
  have hFI : consequentSet (switchedMatrix γ) I = {1} := by
    ext j
    simp only [I, mem_consequentSet_iff, Finset.mem_singleton, exists_eq_left]
    fin_cases j <;> simp [switchedMatrix_def]
  have hFJ : consequentSet (switchedMatrix γ) J = {0, 3} := by
    ext j
    simp only [J, mem_consequentSet_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases j <;> simp [switchedMatrix_def]
  have hIJ : Disjoint I J := by decide
  have hDisjF : Disjoint (consequentSet (switchedMatrix γ) I)
      (consequentSet (switchedMatrix γ) J) := by
    rw [hFI, hFJ]; decide
  have hlt := hGR I J hIJ (by decide) (by decide) hDisjF
  rw [hFI, hFJ] at hlt
  revert hlt
  decide

/-- Exact two-step product formula for $P(a) P(b)$ (Example 2, Equation (26)). -/
theorem switchedMatrix_mul (a b : ℝ) :
    switchedMatrix a * switchedMatrix b =
      !![1 / 2, 0, 0, 1 / 2;
         (1 - a) / 2, a, 0, (1 - a) / 2;
         1 / 2, 0, b, 1 / 2 - b;
         1 / 2, 0, 0, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [switchedMatrix_def, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma switchedMatrix_mul_row_eval (a b : ℝ) :
    ((switchedMatrix a * switchedMatrix b) 0 0 = 1 / 2 ∧
     (switchedMatrix a * switchedMatrix b) 0 1 = 0 ∧
     (switchedMatrix a * switchedMatrix b) 0 2 = 0 ∧
     (switchedMatrix a * switchedMatrix b) 0 3 = 1 / 2) ∧
    ((switchedMatrix a * switchedMatrix b) 1 0 = (1 - a) / 2 ∧
     (switchedMatrix a * switchedMatrix b) 1 1 = a ∧
     (switchedMatrix a * switchedMatrix b) 1 2 = 0 ∧
     (switchedMatrix a * switchedMatrix b) 1 3 = (1 - a) / 2) ∧
    ((switchedMatrix a * switchedMatrix b) 2 0 = 1 / 2 ∧
     (switchedMatrix a * switchedMatrix b) 2 1 = 0 ∧
     (switchedMatrix a * switchedMatrix b) 2 2 = b ∧
     (switchedMatrix a * switchedMatrix b) 2 3 = 1 / 2 - b) ∧
    ((switchedMatrix a * switchedMatrix b) 3 0 = 1 / 2 ∧
     (switchedMatrix a * switchedMatrix b) 3 1 = 0 ∧
     (switchedMatrix a * switchedMatrix b) 3 2 = 0 ∧
     (switchedMatrix a * switchedMatrix b) 3 3 = 1 / 2) := by
  simp [switchedMatrix_mul]

private lemma row_min_sum_switchedMatrix_mul {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (i j : Fin 4) :
    1 - max a (max b (a / 2 + b)) ≤
      ∑ k : Fin 4, min ((switchedMatrix a * switchedMatrix b) i k)
        ((switchedMatrix a * switchedMatrix b) j k) := by
  rcases ha with ⟨ha0, ha1⟩
  rcases hb with ⟨hb0, hb1⟩
  have hmax_a : a ≤ max a (max b (a / 2 + b)) := le_max_left _ _
  have hmax_b : b ≤ max a (max b (a / 2 + b)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hmax_ab : a / 2 + b ≤ max a (max b (a / 2 + b)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hE := switchedMatrix_mul_row_eval a b
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hE]
  · simp; linarith
  · rw [min_eq_right (by linarith), min_eq_left ha0, min_self]; linarith
  · rw [min_self, min_self, min_eq_left hb0, min_eq_right (by linarith)]; linarith
  · simp; linarith
  · rw [min_eq_left (by linarith), min_eq_right ha0, min_self]; linarith
  · simp; linarith
  · rw [min_eq_left (by linarith), min_eq_right ha0, min_eq_left hb0]
    rcases le_total ((1 - a) / 2) (1 / 2 - b) with hcmp | hcmp
    · rw [min_eq_left hcmp]; linarith
    · rw [min_eq_right hcmp]; linarith
  · rw [min_eq_left (by linarith), min_eq_right ha0, min_self]; linarith
  · rw [min_self, min_self, min_eq_right hb0, min_eq_left (by linarith)]; linarith
  · rw [min_eq_right (by linarith), min_eq_left ha0, min_eq_right hb0]
    rcases le_total (1 / 2 - b) ((1 - a) / 2) with hcmp | hcmp
    · rw [min_eq_left hcmp]; linarith
    · rw [min_eq_right hcmp]; linarith
  · simp; linarith
  · rw [min_self, min_self, min_eq_right hb0, min_eq_left (by linarith)]; linarith
  · simp; linarith
  · rw [min_eq_right (by linarith), min_eq_left ha0, min_self]; linarith
  · rw [min_self, min_self, min_eq_left hb0, min_eq_right (by linarith)]; linarith
  · simp; linarith

/-- Exact two-step Dobrushin contraction formula and upper bound
$\delta(P(a) P(b)) = \max\{a, b, a/2 + b\} \le 3/4$ for $a, b \in [0, 1/2]$
(Example 2, Equation (27)). -/
theorem dobrushinCoeff_switchedMatrix_mul {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    dobrushinCoeff (switchedMatrix a * switchedMatrix b) = max a (max b (a / 2 + b)) ∧
      dobrushinCoeff (switchedMatrix a * switchedMatrix b) ≤ 3 / 4 := by
  have hge : 1 - max a (max b (a / 2 + b)) ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun ij : Fin 4 × Fin 4 ↦ ∑ k : Fin 4,
          min ((switchedMatrix a * switchedMatrix b) ij.1 k)
            ((switchedMatrix a * switchedMatrix b) ij.2 k)) :=
    Finset.le_inf' _ _ fun ij _ ↦ row_min_sum_switchedMatrix_mul ha hb ij.1 ij.2
  rcases ha with ⟨ha0, ha1⟩
  rcases hb with ⟨hb0, hb1⟩
  have hE := switchedMatrix_mul_row_eval a b
  have hpair01 :
      Finset.univ.inf' Finset.univ_nonempty
        (fun ij : Fin 4 × Fin 4 ↦ ∑ k : Fin 4,
          min ((switchedMatrix a * switchedMatrix b) ij.1 k)
            ((switchedMatrix a * switchedMatrix b) ij.2 k)) ≤ 1 - a := by
    refine (Finset.inf'_le _ (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))).trans ?_
    rw [Fin.sum_univ_four]
    simp only [hE]
    rw [min_eq_right (by linarith), min_eq_left ha0, min_self]
    linarith
  have hpair12 :
      Finset.univ.inf' Finset.univ_nonempty
        (fun ij : Fin 4 × Fin 4 ↦ ∑ k : Fin 4,
          min ((switchedMatrix a * switchedMatrix b) ij.1 k)
            ((switchedMatrix a * switchedMatrix b) ij.2 k)) ≤
        (1 - a) / 2 + min ((1 - a) / 2) (1 / 2 - b) := by
    refine (Finset.inf'_le _ (Finset.mem_univ ((1 : Fin 4), (2 : Fin 4)))).trans ?_
    rw [Fin.sum_univ_four]
    simp only [hE]
    rw [min_eq_left (by linarith), min_eq_right ha0, min_eq_left hb0]
    linarith
  have hmax_eq : max a (max b (a / 2 + b)) = max a (a / 2 + b) := by
    rw [max_eq_right (by linarith : b ≤ a / 2 + b)]
  have hle :
      Finset.univ.inf' Finset.univ_nonempty
        (fun ij : Fin 4 × Fin 4 ↦ ∑ k : Fin 4,
          min ((switchedMatrix a * switchedMatrix b) ij.1 k)
            ((switchedMatrix a * switchedMatrix b) ij.2 k)) ≤
        1 - max a (max b (a / 2 + b)) := by
    rw [hmax_eq]
    rcases le_total a (a / 2 + b) with hab | hab
    · rw [max_eq_right hab]
      have hmin : min ((1 - a) / 2) (1 / 2 - b) = 1 / 2 - b := min_eq_right (by linarith)
      linarith
    · rw [max_eq_left hab]
      exact hpair01
  have hEq : dobrushinCoeff (switchedMatrix a * switchedMatrix b) =
      max a (max b (a / 2 + b)) := by
    rw [dobrushinCoeff_def]
    linarith
  refine ⟨hEq, ?_⟩
  rw [hEq, hmax_eq]
  exact max_le (by linarith) (by linarith)

/-- Equality $\delta(P(1/2) P(1/2)) = 3/4$ at $a = b = 1/2$
(Example 2, line 420). -/
theorem dobrushinCoeff_switchedMatrix_half_mul_half :
    dobrushinCoeff (switchedMatrix (1 / 2) * switchedMatrix (1 / 2)) = 3 / 4 := by
  have h := (dobrushinCoeff_switchedMatrix_mul
    (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2))
    (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2))).1
  rw [h]
  norm_num

/-- The switched family $\mathcal{P}_{\mathrm{sw}}$ is compact. -/
theorem isCompact_switchedFamily : IsCompact switchedFamily := by
  refine isCompact_Icc.image (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  fin_cases i <;> fin_cases j
  · exact (continuous_const (y := (1 / 2 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]
  · exact (continuous_const (y := (0 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]
  · exact (continuous_const (y := (0 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]
  · exact (continuous_const (y := (1 / 2 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]
  · exact (continuous_const (y := (1 / 2 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]
  · exact (continuous_const (y := (0 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]
  · exact continuous_id.congr fun γ ↦ by simp [switchedMatrix_def]
  · exact ((continuous_const (y := (1 / 2 : ℝ))).sub continuous_id).congr fun γ ↦ by
      simp [switchedMatrix_def]
  · exact (continuous_const (y := (0 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]
  · exact (continuous_const (y := (1 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]
  · exact (continuous_const (y := (0 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]
  · exact (continuous_const (y := (0 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]
  · exact (continuous_const (y := (1 / 2 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]
  · exact (continuous_const (y := (0 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]
  · exact (continuous_const (y := (0 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]
  · exact (continuous_const (y := (1 / 2 : ℝ))).congr fun γ ↦ by simp [switchedMatrix_def]

/-- The two-step worst-case Dobrushin contraction coefficient of $\mathcal{P}_{\mathrm{sw}}$ is
$\theta_{\mathcal{P}_{\mathrm{sw}}, 2} = 3/4$ (Example 2, Equations (27)–(28)). -/
theorem compactContractionCoeff_switchedFamily_two :
    compactContractionCoeff switchedFamily 2 = 3 / 4 := by
  have hNe : switchedFamily.Nonempty :=
    ⟨switchedMatrix (1 / 2), 1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hhalf_mem : switchedMatrix (1 / 2) * switchedMatrix (1 / 2) ∈
      prodSet switchedFamily 2 := by
    refine ⟨[switchedMatrix (1 / 2), switchedMatrix (1 / 2)], rfl, ?_, by simp⟩
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> exact ⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hge : (3 / 4 : ℝ) ≤ compactContractionCoeff switchedFamily 2 := by
    rw [← dobrushinCoeff_switchedMatrix_half_mul_half]
    exact dobrushinCoeff_le_compactContractionCoeff isCompact_switchedFamily hhalf_mem
  obtain ⟨M, ⟨L, hlen, hL, rfl⟩, hMeq⟩ :=
    exists_mem_prodSet_dobrushinCoeff_eq isCompact_switchedFamily hNe 2
  have hle : compactContractionCoeff switchedFamily 2 ≤ 3 / 4 := by
    rw [← hMeq]
    rcases List.length_eq_two.mp hlen with ⟨P₁, P₂, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hL P₁ List.mem_cons_self
    obtain ⟨b, hb, rfl⟩ := hL P₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa using (dobrushinCoeff_switchedMatrix_mul ha hb).2
  exact le_antisymm hle hge

/-- **Example 2 (Uniform switched consensus rate)** (`\label{ex:switchedfamily}`,
Equation (28)):
For any switching sequence $\gamma : \mathbb{N} \to [0, 1/2]$ and initial state
$x_0 \in \mathbb{R}^4$, $\Delta(x(k)) \le (3/4)^{\lfloor k/2 \rfloor} \Delta(x(0))$, and
$\mathcal{P}_{\mathrm{sw}}$ is a consensus set. -/
theorem switchedFamily_disagreement_bound
    (γ : ℕ → ℝ) (hγ : ∀ k, γ k ∈ Set.Icc (0 : ℝ) (1 / 2))
    (x₀ : Fin 4 → ℝ) (k : ℕ) :
    spanSeminorm (stateTrajectory (fun t ↦ switchedMatrix (γ t)) x₀ k) ≤
      (3 / 4 : ℝ) ^ (k / 2) * spanSeminorm x₀ ∧
      IsConsensusSet switchedFamily := by
  have hNe : switchedFamily.Nonempty := ⟨switchedMatrix (γ 0), γ 0, hγ 0, rfl⟩
  have hThm := (thm_TBhorizon (n := 4) (r := 2) (by decide) (by decide) (by decide)).2
    switchedFamily switchedFamily_subset_fixedCoreBlockClass isCompact_switchedFamily hNe
  have hhor : fixedCoreHorizon 4 2 = 2 := rfl
  have hrate := (hThm.2 (fun t ↦ switchedMatrix (γ t))
    (fun t ↦ ⟨γ t, hγ t, rfl⟩) k).2 x₀
  rw [hhor, compactContractionCoeff_switchedFamily_two] at hrate
  exact ⟨hrate,
    isConsensusSet_of_isCompact_subset_fixedCoreBlockClass
      switchedFamily_subset_fixedCoreBlockClass isCompact_switchedFamily⟩

/-! ### 5. Example 3: Why Row-Allowability of $P_{21}$ Is Needed -/

/-- The first $3 \times 3$ stochastic matrix $P_0$ of **Example 3** (`\label{ex:rowallowable}`,
Equation (29)). -/
noncomputable def exRowAllowableP0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 0, 1 / 2;
     0, 1, 0;
     0, 1, 0]

/-- Definitional equation for `exRowAllowableP0`. -/
theorem exRowAllowableP0_def :
    exRowAllowableP0 =
      !![1 / 2, 0, 1 / 2;
         0, 1, 0;
         0, 1, 0] := by rfl

/-- The second $3 \times 3$ stochastic matrix $Q_0$ of **Example 3** (`\label{ex:rowallowable}`,
Equation (29)). -/
noncomputable def exRowAllowableQ0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, 1 / 2, 1 / 2;
     1, 0, 0]

/-- Definitional equation for `exRowAllowableQ0`. -/
theorem exRowAllowableQ0_def :
    exRowAllowableQ0 =
      !![1, 0, 0;
         0, 1 / 2, 1 / 2;
         1, 0, 0] := by rfl

/-- Both $P_0$ and $Q_0$ are row-stochastic. -/
theorem exRowAllowableP0_Q0_mem_rowStochastic :
    exRowAllowableP0 ∈ rowStochastic ℝ (Fin 3) ∧
      exRowAllowableQ0 ∈ rowStochastic ℝ (Fin 3) := by
  constructor <;> rw [mem_rowStochastic_iff_sum]
  · refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [exRowAllowableP0_def]
    · fin_cases i <;> simp [exRowAllowableP0_def, Fin.sum_univ_three]
      norm_num
  · refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [exRowAllowableQ0_def]
    · fin_cases i <;> simp [exRowAllowableQ0_def, Fin.sum_univ_three]
      norm_num

/-- Both $P_0$ and $Q_0$ in **Example 3** are SIA (`\label{ex:rowallowable}`, line 438). -/
theorem isSIA_exRowAllowableP0_and_Q0 :
    IsSIA exRowAllowableP0 ∧ IsSIA exRowAllowableQ0 := by
  obtain ⟨hP, hQ⟩ := exRowAllowableP0_Q0_mem_rowStochastic
  rw [isSIA_iff_exists_pow_isScrambling hP, isSIA_iff_exists_pow_isScrambling hQ]
  constructor
  · refine ⟨2, by decide,
      isRowAllowable_of_mem_rowStochastic (Submonoid.pow_mem _ hP 2), fun i j ↦ ⟨1, ?_, ?_⟩⟩
    · fin_cases i <;>
        simp [sq, exRowAllowableP0_def, Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j <;>
        simp [sq, exRowAllowableP0_def, Matrix.mul_apply, Fin.sum_univ_three]
  · refine ⟨2, by decide,
      isRowAllowable_of_mem_rowStochastic (Submonoid.pow_mem _ hQ 2), fun i j ↦ ⟨0, ?_, ?_⟩⟩
    · fin_cases i <;>
        simp [sq, exRowAllowableQ0_def, Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j <;>
        simp [sq, exRowAllowableQ0_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- The leading $1 \times 1$ blocks of $P_0$ and $Q_0$ are `GR`, while their lower-left blocks at
order $1$ are not row-allowable (Example 3, lines 438–439). -/
theorem exRowAllowableP0_Q0_blocks :
    IsGR (leadingBlock exRowAllowableP0 1 (by decide)) ∧
      IsGR (leadingBlock exRowAllowableQ0 1 (by decide)) ∧
      ¬IsRowAllowable (lowerLeftBlock exRowAllowableP0 1 (by decide)) ∧
      ¬IsRowAllowable (lowerLeftBlock exRowAllowableQ0 1 (by decide)) := by
  have hP11 : IsScrambling (leadingBlock exRowAllowableP0 1 (by decide)) := by
    refine ⟨⟨fun i j ↦ ?_, fun i ↦ ⟨0, ?_⟩⟩, fun i j ↦ ⟨0, ?_, ?_⟩⟩
    · fin_cases i; fin_cases j; simp [leadingBlock_apply, exRowAllowableP0_def]
    · fin_cases i; simp [leadingBlock_apply, exRowAllowableP0_def]
    · fin_cases i; simp [leadingBlock_apply, exRowAllowableP0_def]
    · fin_cases j; simp [leadingBlock_apply, exRowAllowableP0_def]
  have hQ11 : IsScrambling (leadingBlock exRowAllowableQ0 1 (by decide)) := by
    refine ⟨⟨fun i j ↦ ?_, fun i ↦ ⟨0, ?_⟩⟩, fun i j ↦ ⟨0, ?_, ?_⟩⟩
    · fin_cases i; fin_cases j; simp [leadingBlock_apply, exRowAllowableQ0_def]
    · fin_cases i; simp [leadingBlock_apply, exRowAllowableQ0_def]
    · fin_cases i; simp [leadingBlock_apply, exRowAllowableQ0_def]
    · fin_cases j; simp [leadingBlock_apply, exRowAllowableQ0_def]
  refine ⟨isGR_of_isScrambling hP11, isGR_of_isScrambling hQ11, ?_, ?_⟩
  · rintro ⟨_, hRA⟩
    obtain ⟨j, hj⟩ := hRA 0
    fin_cases j
    simp [lowerLeftBlock_apply, exRowAllowableP0_def] at hj
  · rintro ⟨_, hRA⟩
    obtain ⟨j, hj⟩ := hRA 0
    fin_cases j
    simp [lowerLeftBlock_apply, exRowAllowableQ0_def] at hj

/-- Explicit product formula for $P_0 Q_0$ in **Example 3** (`\label{ex:rowallowable}`,
line 440). -/
theorem exRowAllowableP0_mul_Q0 :
    exRowAllowableP0 * exRowAllowableQ0 =
      !![1, 0, 0;
         0, 1 / 2, 1 / 2;
         0, 1 / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exRowAllowableP0_def, exRowAllowableQ0_def, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

/-- **Example 3 (`\label{ex:rowallowable}`, lines 439–443)**:
The product $P_0 Q_0$ has two disjoint terminal classes $\{0\}$ and $\{1, 2\}$ (corresponding to
$\{1\}$ and $\{2, 3\}$ in 1-indexed notation) and is therefore not SIA. -/
theorem exRowAllowable_mul_terminalClasses_and_not_isSIA :
    IsTerminalClass (exRowAllowableP0 * exRowAllowableQ0) {0} ∧
      IsTerminalClass (exRowAllowableP0 * exRowAllowableQ0) {1, 2} ∧
      ¬IsSIA (exRowAllowableP0 * exRowAllowableQ0) := by
  have hC0 : IsClosedStateSet (exRowAllowableP0 * exRowAllowableQ0) {0} := by
    refine ⟨Finset.singleton_nonempty 0, fun j hj ↦ ?_⟩
    rw [mem_consequentSet_iff] at hj
    obtain ⟨i, hi, hij⟩ := hj
    rw [Finset.mem_singleton] at hi ⊢
    subst hi
    fin_cases j <;> simp [exRowAllowableP0_mul_Q0] at hij ⊢
  have hT0 : IsTerminalClass (exRowAllowableP0 * exRowAllowableQ0) {0} := by
    refine ⟨hC0, fun C' hC' ⟨hNe, _⟩ ↦ ?_⟩
    have hEq : C' = ∅ := Finset.ssubset_singleton_iff.mp hC'
    subst hEq
    exact Finset.not_nonempty_empty hNe
  have hC12 : IsClosedStateSet (exRowAllowableP0 * exRowAllowableQ0) {1, 2} := by
    refine ⟨by decide, fun j hj ↦ ?_⟩
    rw [mem_consequentSet_iff] at hj
    obtain ⟨i, hi, hij⟩ := hj
    fin_cases i <;> fin_cases j <;>
      simp [exRowAllowableP0_mul_Q0] at hi hij ⊢
  have hT12 : IsTerminalClass (exRowAllowableP0 * exRowAllowableQ0) {1, 2} := by
    refine ⟨hC12, fun C' hC' ⟨⟨x, hx⟩, hSub⟩ ↦ ?_⟩
    have hx12 : x ∈ ({1, 2} : Finset (Fin 3)) := hC'.1 hx
    have h1mem : (1 : Fin 3) ∈ C' := by
      apply hSub
      rw [mem_consequentSet_iff]
      refine ⟨x, hx, ?_⟩
      fin_cases x <;> simp [exRowAllowableP0_mul_Q0] at hx12 ⊢
    have h2mem : (2 : Fin 3) ∈ C' := by
      apply hSub
      rw [mem_consequentSet_iff]
      refine ⟨x, hx, ?_⟩
      fin_cases x <;> simp [exRowAllowableP0_mul_Q0] at hx12 ⊢
    refine hC'.2 (fun y hy ↦ ?_)
    fin_cases y <;> simp at hy <;> [exact h1mem; exact h2mem]
  obtain ⟨hP, hQ⟩ := exRowAllowableP0_Q0_mem_rowStochastic
  exact ⟨hT0, hT12,
    not_isSIA_of_disjoint_isClosedStateSet (Submonoid.mul_mem _ hP hQ) hC0 hC12 (by decide)⟩

end Papers.arxiv_2609_05050
