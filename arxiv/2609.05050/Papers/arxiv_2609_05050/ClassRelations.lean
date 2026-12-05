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

public import Papers.arxiv_2609_05050.AlmostSarymsakov
public import Papers.arxiv_2609_05050.FixedCoreBlock
public import Papers.arxiv_2609_05050.SupportUpperHull

/-!
# Sections V–VI: Sharpness, Structural Counterexamples, and Relations Among the Classes

Formalizes the remaining remarks and examples of Section V (lines 605–706) and all class
relations of Section VI (`Relations Among the Classes`, Table I, lines 708–736) of
`arXiv:2609.05050`:

* **Remark 5 (`Origin and sharpness of the bound`, ll. 605–636)**: Explicit $3 \times 3$ matrices
  $A_1, A_3 \in \mathcal{T}_{\mathrm{AS}}(2)$ and $A_2 \in \mathcal{T}_{\mathrm{AS}}(3)$ whose
  product $A_1 A_2 A_3$ is not scrambling, proving exactness
  $h_{\mathrm{scr}}(\mathcal{T}_{\mathrm{AS}}) = L_3 = 4$ at $n = 3$.
* **Example 4 (`\label{ex:higherGE}`, ll. 638–664)**: Explicit $P_b \in \mathcal{T}_{\mathrm{B}}(2)$
  and $Q_b \in \mathcal{T}_{\mathrm{B}}(3)$ showing $P_b \notin \mathcal{T}_{\mathrm{NE}}(2)$,
  $P_b Q_b$ has two disjoint terminal classes $\{1, 2\}$ and $\{3\}$ and is not SIA, and
  $\bigcup_{r=1}^3 \mathcal{T}_{\mathrm{B}}(r)$ is not a semigroup.
* **Remark 6 (`Common ordering`, ll. 666–691)**: For any permutation matrix $\Pi$, the conjugate
  class $\Pi^{\mathsf{T}} \mathcal{T}_{\mathrm{AS}} \Pi$ is a semigroup, while mixing two
  differently ordered almost Sarymsakov matrices ($A \in \mathcal{T}_{\mathrm{AS}}$ and $B$ almost
  Sarymsakov under $(2, 3, 1)$) produces a non-SIA product $AB$.
* **Remark 7 (`\label{rem:cxpm}`, ll. 693–705)**: For $R \in \mathcal{T}_0$,
  $\mathcal{T}_0 = \mathcal{E}(R) = \mathcal{U}(R) \subsetneq \mathcal{T}_{\mathrm{AS}}$ for
  $n \ge 3$; for $R$ in Example 1 and $\tilde{R}$ in Remark 7, both lie in
  $\mathcal{T}_{\mathrm{AS}}(2) \setminus \mathcal{T}_0$ with squares in $\mathcal{T}_0$,
  yielding $\mathcal{T}_0 \subsetneq \mathcal{E}(R) \subsetneq \mathcal{U}(R) \subsetneq
  \mathcal{T}_{\mathrm{AS}}$ (recording that $\mathcal{E}(R) \neq \mathcal{U}(R)$) and
  $\mathcal{T}_0 \subsetneq \mathcal{E}(\tilde{R}) = \mathcal{U}(\tilde{R}) \subsetneq
  \mathcal{T}_{\mathrm{AS}}$, so neither $\mathcal{U}(R)$ nor $\mathcal{U}(\tilde{R})$ is the
  largest SIA semigroup containing $\mathcal{E}(R)$ or $\mathcal{E}(\tilde{R})$.
* **Section VI (`Relations Among the Classes`, Table I, ll. 708–736)**: Complete formalization of
  all inclusions, strict inclusions, and incomparabilities with $\mathcal{T}_0$:
  $\mathcal{T}_{\mathrm{B}}(1) \subsetneq \mathcal{T}_0$ ($n \ge 2$), incomparability of
  $\mathcal{T}_{\mathrm{B}}(r)$ and $\mathcal{T}_0$ ($2 \le r < n$),
  $\mathcal{T}_{\mathrm{B}}(n) = \mathcal{T}_0$, and $\mathcal{T}_0 \subsetneq
  \mathcal{T}_{\mathrm{NE}}$ ($n \ge 2$).
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2609_05050

/-! ### 1. Remark 5: Sharpness of the Universal Bound at `n = 3` (`L_3 = 4`) -/

/-- Matrix $A_1 \in \mathcal{T}_{\mathrm{AS}}(2)$ from Remark 5 (lines 608–612; identical to
$R$ in Example 1). -/
noncomputable def remSharpA1 : Matrix (Fin 3) (Fin 3) ℝ := exUpperR

/-- Definitional equation for `remSharpA1`. -/
theorem remSharpA1_def : remSharpA1 = exUpperR := by rfl

/-- Matrix $A_2 \in \mathcal{T}_{\mathrm{AS}}(3)$ from Remark 5 (lines 614–618; identical to
$Q_b$ in Example 4). -/
noncomputable def remSharpA2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0;
     0, 0, 1;
     1 / 2, 0, 1 / 2]

/-- Definitional equation for `remSharpA2`. -/
theorem remSharpA2_def :
    remSharpA2 =
      !![1 / 2, 1 / 2, 0;
         0, 0, 1;
         1 / 2, 0, 1 / 2] := by rfl

/-- Matrix $A_3 \in \mathcal{T}_{\mathrm{AS}}(2)$ from Remark 5 (lines 621–625; identical to
$A_3$ of Equation (41), $A$ in Remark 6, and $\tilde{R}$ in Remark 7). -/
noncomputable def remSharpA3 : Matrix (Fin 3) (Fin 3) ℝ := strictWitnessMatrix 3

/-- Definitional equation for `remSharpA3`. -/
theorem remSharpA3_def : remSharpA3 = strictWitnessMatrix 3 := by rfl

/-- Explicit entrywise form of `remSharpA3` matching Remark 5 (ll. 621–625), Remark 6
(ll. 669–673), and Remark 7 (ll. 697–701). -/
theorem remSharpA3_eq_of :
    remSharpA3 =
      !![1, 0, 0;
         1, 0, 0;
         0, 1 / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [remSharpA3_def, strictWitnessMatrix_apply]

/-- `remSharpA1` belongs to $\mathcal{T}_{\mathrm{AS}}(2)$ (Remark 5, l. 627). -/
theorem remSharpA1_mem_almostSarymsakovClassAt_two :
    remSharpA1 ∈ almostSarymsakovClassAt 3 2 := by
  rw [remSharpA1_def, mem_almostSarymsakovClassAt_iff (by omega) (by omega),
    mem_nestedExpansionClassAt_iff (by omega) (by omega)]
  refine ⟨⟨exUpperR_mem_rowStochastic, ?_, ?_⟩, ?_⟩
  · refine isGR_of_isScrambling ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [leadingBlock_apply, exUpperR_def]
    · fin_cases i <;>
        exact ⟨0, by simp [leadingBlock_apply, exUpperR_def]⟩
    · fin_cases i <;> fin_cases j <;>
        exact ⟨0, by simp [leadingBlock_apply, exUpperR_def],
          by simp [leadingBlock_apply, exUpperR_def]⟩
  · intro s hs
    have hs3 : s = 3 := by omega
    subst hs3
    have hlead : leadingBlock exUpperR 3 hs.2 = exUpperR := by ext i j; rfl
    rw [hlead]
    exact isGE_exUpperR
  · refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i; fin_cases j <;>
        simp [lowerLeftBlock_apply, exUpperR_def]
    · fin_cases i
      exact ⟨1, by simp [lowerLeftBlock_apply, exUpperR_def]⟩

/-- `remSharpA2` is row-stochastic. -/
theorem remSharpA2_mem_rowStochastic : remSharpA2 ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [remSharpA2_def]
  · fin_cases i <;> simp [remSharpA2_def, Fin.sum_univ_three] <;> norm_num

private lemma remSharpA2_consequent_singleton :
    consequentSet remSharpA2 {0} = {0, 1} ∧
      consequentSet remSharpA2 {1} = {2} ∧
      consequentSet remSharpA2 {2} = {0, 2} := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext j
    fin_cases j <;> simp [mem_consequentSet_iff, remSharpA2_def]

/-- `remSharpA2` has the `GR` property and belongs to $\mathcal{T}_0 =
\mathcal{T}_{\mathrm{AS}}(3)$ (Remark 5, l. 627, and Example 4, l. 653). -/
theorem remSharpA2_mem_sarymsakovClass : remSharpA2 ∈ SarymsakovClass 3 := by
  refine ⟨remSharpA2_mem_rowStochastic,
    isRowAllowable_of_mem_rowStochastic remSharpA2_mem_rowStochastic, ?_⟩
  intro I J hIJ hI hJ hDisj
  have h01 : 0 ∈ consequentSet remSharpA2 {0} ∧ 1 ∈ consequentSet remSharpA2 {0} := by
    simp [remSharpA2_consequent_singleton.1]
  have h12 : 2 ∈ consequentSet remSharpA2 {1} := by
    simp [remSharpA2_consequent_singleton.2.1]
  have h20 : 0 ∈ consequentSet remSharpA2 {2} ∧ 2 ∈ consequentSet remSharpA2 {2} := by
    simp [remSharpA2_consequent_singleton.2.2]
  have hMono : ∀ {x : Fin 3} {S : Finset (Fin 3)},
      x ∈ S → consequentSet remSharpA2 {x} ⊆ consequentSet remSharpA2 S :=
    fun hx ↦ consequentSet_mono remSharpA2 (Finset.singleton_subset_iff.mpr hx)
  have h02_opp : ¬((0 : Fin 3) ∈ I ∧ (2 : Fin 3) ∈ J) ∧
      ¬((2 : Fin 3) ∈ I ∧ (0 : Fin 3) ∈ J) := by
    constructor
    · rintro ⟨h0I, h2J⟩
      exact Finset.disjoint_left.mp hDisj (hMono h0I h01.1) (hMono h2J h20.1)
    · rintro ⟨h2I, h0J⟩
      exact Finset.disjoint_left.mp hDisj (hMono h2I h20.1) (hMono h0J h01.1)
  have h12_opp : ¬((1 : Fin 3) ∈ I ∧ (2 : Fin 3) ∈ J) ∧
      ¬((2 : Fin 3) ∈ I ∧ (1 : Fin 3) ∈ J) := by
    constructor
    · rintro ⟨h1I, h2J⟩
      exact Finset.disjoint_left.mp hDisj (hMono h1I h12) (hMono h2J h20.2)
    · rintro ⟨h2I, h1J⟩
      exact Finset.disjoint_left.mp hDisj (hMono h2I h20.2) (hMono h1J h12)
  have h2_not_I : (2 : Fin 3) ∉ I := by
    intro h2I
    obtain ⟨j, hj⟩ := hJ
    fin_cases j
    · exact h02_opp.2 ⟨h2I, hj⟩
    · exact h12_opp.2 ⟨h2I, hj⟩
    · exact Finset.disjoint_left.mp hIJ h2I hj
  have h2_not_J : (2 : Fin 3) ∉ J := by
    intro h2J
    obtain ⟨i, hi⟩ := hI
    fin_cases i
    · exact h02_opp.1 ⟨hi, h2J⟩
    · exact h12_opp.1 ⟨hi, h2J⟩
    · exact Finset.disjoint_left.mp hIJ hi h2J
  have hIJ_sub : I ∪ J ⊆ {0, 1} := by
    intro x hx
    fin_cases x
    · simp
    · simp
    · rcases Finset.mem_union.mp hx with h | h
      · exact absurd h h2_not_I
      · exact absurd h h2_not_J
  have h0_mem : (0 : Fin 3) ∈ I ∪ J := by
    obtain ⟨i, hi⟩ := hI
    obtain ⟨j, hj⟩ := hJ
    fin_cases i <;> fin_cases j
    · exact absurd hj (Finset.disjoint_left.mp hIJ hi)
    · exact Finset.mem_union_left _ hi
    · exact absurd hj h2_not_J
    · exact Finset.mem_union_right _ hj
    · exact absurd hj (Finset.disjoint_left.mp hIJ hi)
    · exact absurd hj h2_not_J
    · exact absurd hi h2_not_I
    · exact absurd hi h2_not_I
    · exact absurd hi h2_not_I
  have h1_mem : (1 : Fin 3) ∈ I ∪ J := by
    obtain ⟨i, hi⟩ := hI
    obtain ⟨j, hj⟩ := hJ
    fin_cases i <;> fin_cases j
    · exact absurd hj (Finset.disjoint_left.mp hIJ hi)
    · exact Finset.mem_union_right _ hj
    · exact absurd hj h2_not_J
    · exact Finset.mem_union_left _ hi
    · exact absurd hj (Finset.disjoint_left.mp hIJ hi)
    · exact absurd hj h2_not_J
    · exact absurd hi h2_not_I
    · exact absurd hi h2_not_I
    · exact absurd hi h2_not_I
  have hF_univ : consequentSet remSharpA2 I ∪ consequentSet remSharpA2 J = Finset.univ := by
    rw [← consequentSet_union]
    ext k
    simp only [Finset.mem_univ, iff_true]
    fin_cases k
    · exact hMono h0_mem h01.1
    · exact hMono h0_mem h01.2
    · exact hMono h1_mem h12
  rw [hF_univ, Finset.card_univ, Fintype.card_fin]
  have hcard : (I ∪ J).card ≤ 2 :=
    (Finset.card_le_card hIJ_sub).trans (by decide)
  omega

/-- `remSharpA2` belongs to $\mathcal{T}_{\mathrm{AS}}(3)$. -/
theorem remSharpA2_mem_almostSarymsakovClassAt_three :
    remSharpA2 ∈ almostSarymsakovClassAt 3 3 := by
  rw [almostSarymsakovClassAt_self (by omega)]
  exact remSharpA2_mem_sarymsakovClass

/-- `remSharpA3` belongs to $\mathcal{T}_{\mathrm{AS}}(2)$. -/
theorem remSharpA3_mem_almostSarymsakovClassAt_two :
    remSharpA3 ∈ almostSarymsakovClassAt 3 2 :=
  strictWitnessMatrix_mem_almostSarymsakovClassAt (by omega)

/-- Explicit product $A_1 A_2 A_3$ in Remark 5 (lines 629–633). -/
theorem remSharpA1_mul_A2_mul_A3 :
    remSharpA1 * remSharpA2 * remSharpA3 =
      !![1, 0, 0;
         1 / 2, 1 / 4, 1 / 4;
         0, 1 / 2, 1 / 2] := by
  ext i j
  rw [remSharpA1_def, remSharpA3_eq_of]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, exUpperR_def, remSharpA2_def] <;> norm_num

/-- The $3$-factor product $A_1 A_2 A_3$ is not scrambling (rows $0$ and $2$ have disjoint
supports $\{0\}$ and $\{1, 2\}$; Remark 5, ll. 628–635). -/
theorem not_isScrambling_remSharpA1_mul_A2_mul_A3 :
    ¬IsScrambling (remSharpA1 * remSharpA2 * remSharpA3) := by
  intro hScr
  obtain ⟨k, h0k, h2k⟩ := hScr.2 0 2
  rw [remSharpA1_mul_A2_mul_A3] at h0k h2k
  fin_cases k
  · norm_num at h2k
  · norm_num at h0k
  · norm_num at h0k

/-- **Remark 5 (`Origin and sharpness of the bound`, ll. 605–636)**:
For $n = 3$, three factors from $\mathcal{T}_{\mathrm{AS}}$ do not suffice for scrambling,
whereas Theorem 5 guarantees scrambling at $L_3 = 4$; hence
$h_{\mathrm{scr}}(\mathcal{T}_{\mathrm{AS}}) = 4 = L_3$. -/
theorem scramblingHorizon_almostSarymsakovClass_three :
    scramblingHorizon (almostSarymsakovClass 3) = 4 ∧
      scramblingHorizon (almostSarymsakovClass 3) = universalHorizonBound 3 := by
  have hle : scramblingHorizon (almostSarymsakovClass 3) ≤ 4 := by
    simpa [universalHorizonBound_apply] using
      scramblingHorizon_almostSarymsakovClass_le (n := 3) (by omega)
  have hA1 : remSharpA1 ∈ almostSarymsakovClass 3 :=
    mem_almostSarymsakovClass_iff.mpr
      ⟨2, ⟨by omega, by omega⟩, remSharpA1_mem_almostSarymsakovClassAt_two⟩
  have hA2 : remSharpA2 ∈ almostSarymsakovClass 3 :=
    mem_almostSarymsakovClass_iff.mpr
      ⟨3, ⟨by omega, by omega⟩, remSharpA2_mem_almostSarymsakovClassAt_three⟩
  have hA3 : remSharpA3 ∈ almostSarymsakovClass 3 :=
    mem_almostSarymsakovClass_iff.mpr
      ⟨2, ⟨by omega, by omega⟩, remSharpA3_mem_almostSarymsakovClassAt_two⟩
  have hmem3 :
      remSharpA1 * remSharpA2 * remSharpA3 ∈ prodSet (almostSarymsakovClass 3) 3 := by
    refine ⟨[remSharpA1, remSharpA2, remSharpA3], rfl, ?_, by simp [Matrix.mul_assoc]⟩
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> assumption
  have hge : 4 ≤ scramblingHorizon (almostSarymsakovClass 3) := by
    have hne : {h : ℕ | 1 ≤ h ∧
        prodSet (almostSarymsakovClass 3) h ⊆ ScramblingStochasticClass 3}.Nonempty :=
      ⟨4, by omega, prodSet_almostSarymsakovClass_subset_scrambling (n := 3) (h := 4)
        (by omega) (by simp [universalHorizonBound_apply])⟩
    have hspec := Nat.sInf_mem hne
    rw [← scramblingHorizon_def] at hspec
    by_contra hlt
    push Not at hlt
    have h1le : 1 ≤ scramblingHorizon (almostSarymsakovClass 3) := hspec.1
    have hsub := hspec.2
    have h1 : scramblingHorizon (almostSarymsakovClass 3) = 1 ∨
        scramblingHorizon (almostSarymsakovClass 3) = 2 ∨
        scramblingHorizon (almostSarymsakovClass 3) = 3 := by omega
    rcases h1 with hh1 | hh2 | hh3
    · have hA1_mem : remSharpA1 ∈
          prodSet (almostSarymsakovClass 3) (scramblingHorizon (almostSarymsakovClass 3)) :=
        ⟨[remSharpA1], by simp [hh1], fun P hP ↦ by
          simp only [List.mem_singleton] at hP; exact hP ▸ hA1, by simp⟩
      have hScr1 := (hsub hA1_mem).2
      have hScr12 := isScrambling_mul_right_of_mem_rowStochastic exUpperR_mem_rowStochastic
        remSharpA2_mem_rowStochastic hScr1
      have hScr3 := isScrambling_mul_right_of_mem_rowStochastic
        (Submonoid.mul_mem _ exUpperR_mem_rowStochastic remSharpA2_mem_rowStochastic)
        (strictWitnessMatrix_mem_rowStochastic (by omega)) hScr12
      exact not_isScrambling_remSharpA1_mul_A2_mul_A3 hScr3
    · have hA12_mem : remSharpA1 * remSharpA2 ∈
          prodSet (almostSarymsakovClass 3) (scramblingHorizon (almostSarymsakovClass 3)) := by
        refine ⟨[remSharpA1, remSharpA2], by simp [hh2], ?_, by simp⟩
        intro P hP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl <;> assumption
      have hScr12 := (hsub hA12_mem).2
      have hScr3 := isScrambling_mul_right_of_mem_rowStochastic
        (Submonoid.mul_mem _ exUpperR_mem_rowStochastic remSharpA2_mem_rowStochastic)
        (strictWitnessMatrix_mem_rowStochastic (by omega)) hScr12
      exact not_isScrambling_remSharpA1_mul_A2_mul_A3 hScr3
    · rw [hh3] at hsub
      exact not_isScrambling_remSharpA1_mul_A2_mul_A3 (hsub hmem3).2
  have heq : scramblingHorizon (almostSarymsakovClass 3) = 4 := le_antisymm hle hge
  exact ⟨heq, by simp [heq, universalHorizonBound_apply]⟩

/-! ### 2. Example 4: Why Higher-Order `GE` Is Needed -/

/-- Matrix $P_b \in \mathcal{T}_{\mathrm{B}}(2)$ from Example 4 (`\label{ex:higherGE}`,
lines 642–646). -/
def exHigherGEPb : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     1, 0, 0;
     0, 1, 0]

/-- Definitional equation for `exHigherGEPb`. -/
theorem exHigherGEPb_def :
    exHigherGEPb =
      !![1, 0, 0;
         1, 0, 0;
         0, 1, 0] := by rfl

/-- Matrix $Q_b \in \mathcal{T}_{\mathrm{B}}(3)$ from Example 4 (`\label{ex:higherGE}`,
lines 649–653; identical to `remSharpA2`). -/
noncomputable def exHigherGEQb : Matrix (Fin 3) (Fin 3) ℝ := remSharpA2

/-- Definitional equation for `exHigherGEQb`. -/
theorem exHigherGEQb_def : exHigherGEQb = remSharpA2 := by rfl

/-- `exHigherGEPb` belongs to $\mathcal{T}_{\mathrm{B}}(2)$, is not `GE`, and therefore does not
belong to $\mathcal{T}_{\mathrm{NE}}(2)$ (Example 4, ll. 642–664). -/
theorem exHigherGEPb_mem_TB_and_not_isGE :
    exHigherGEPb ∈ fixedCoreBlockClass 3 2 ∧
      ¬IsGE exHigherGEPb ∧
      exHigherGEPb ∉ nestedExpansionClassAt 3 2 := by
  have hStoch : exHigherGEPb ∈ rowStochastic ℝ (Fin 3) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [exHigherGEPb_def]
    · fin_cases i <;> simp [exHigherGEPb_def, Fin.sum_univ_three]
  have hTB : exHigherGEPb ∈ fixedCoreBlockClass 3 2 := by
    rw [mem_fixedCoreBlockClass_iff (by omega) (by omega)]
    refine ⟨hStoch, ?_, ?_⟩
    · refine isGR_of_isScrambling ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun i j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [leadingBlock_apply, exHigherGEPb_def]
      · fin_cases i <;> exact ⟨0, by simp [leadingBlock_apply, exHigherGEPb_def]⟩
      · fin_cases i <;> fin_cases j <;>
          exact ⟨0, by simp [leadingBlock_apply, exHigherGEPb_def],
            by simp [leadingBlock_apply, exHigherGEPb_def]⟩
    · refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i; fin_cases j <;> simp [lowerLeftBlock_apply, exHigherGEPb_def]
      · fin_cases i; exact ⟨1, by simp [lowerLeftBlock_apply, exHigherGEPb_def]⟩
  have hNotGE : ¬IsGE exHigherGEPb := by
    intro hGE
    have hFI : consequentSet exHigherGEPb ({0, 1} : Finset (Fin 3)) = {0} := by
      ext j; fin_cases j <;> simp [mem_consequentSet_iff, exHigherGEPb_def]
    have hFJ : consequentSet exHigherGEPb ({2} : Finset (Fin 3)) = {1} := by
      ext j; fin_cases j <;> simp [mem_consequentSet_iff, exHigherGEPb_def]
    have hcard := hGE.2 ({0, 1} : Finset (Fin 3)) ({2} : Finset (Fin 3))
      (by decide) (by decide) (by decide) (by rw [hFI, hFJ]; decide)
    rw [hFI, hFJ] at hcard
    have h1 : (({0, 1} : Finset (Fin 3)) ∪ {2}).card = 3 := by decide
    have h2 : (({0} : Finset (Fin 3)) ∪ {1}).card = 2 := by decide
    omega
  have hNotTNE : exHigherGEPb ∉ nestedExpansionClassAt 3 2 := by
    rw [mem_nestedExpansionClassAt_iff (by omega) (by omega)]
    intro h
    have h3 := h.2.2 3 ⟨by omega, le_rfl⟩
    have hlead : leadingBlock exHigherGEPb 3 le_rfl = exHigherGEPb := by ext i j; rfl
    exact hNotGE (hlead ▸ h3)
  exact ⟨hTB, hNotGE, hNotTNE⟩

/-- Explicit product $P_b Q_b$ in Example 4 (`\label{ex:higherGE}`, ll. 657–662). -/
theorem exHigherGEPb_mul_Qb :
    exHigherGEPb * exHigherGEQb =
      !![1 / 2, 1 / 2, 0;
         1 / 2, 1 / 2, 0;
         0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, exHigherGEPb_def, exHigherGEQb_def,
      remSharpA2_def]

private lemma two_terminal_classes_block_diag {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M = !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 1]) :
    M ∈ rowStochastic ℝ (Fin 3) ∧
      IsTerminalClass M ({0, 1} : Finset (Fin 3)) ∧
      IsTerminalClass M ({2} : Finset (Fin 3)) ∧
      ¬IsSIA M := by
  subst hM
  have hStoch :
      (!![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) ∈
        rowStochastic ℝ (Fin 3) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
  have hF01 :
      consequentSet (!![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)
        ({0, 1} : Finset (Fin 3)) = {0, 1} := by
    ext j; fin_cases j <;> simp [mem_consequentSet_iff]
  have hF2 :
      consequentSet (!![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)
        ({2} : Finset (Fin 3)) = {2} := by
    ext j; fin_cases j <;> simp [mem_consequentSet_iff]
  have hC01 :
      IsClosedStateSet (!![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)
        ({0, 1} : Finset (Fin 3)) :=
    ⟨by decide, by rw [hF01]⟩
  have hC2 :
      IsClosedStateSet (!![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)
        ({2} : Finset (Fin 3)) :=
    ⟨by decide, by rw [hF2]⟩
  have hT01 :
      IsTerminalClass (!![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)
        ({0, 1} : Finset (Fin 3)) := by
    refine ⟨hC01, fun C' hC'sub hC'closed ↦ ?_⟩
    obtain ⟨x, hx⟩ := hC'closed.1
    have hx01 : x ∈ ({0, 1} : Finset (Fin 3)) := hC'sub.1 hx
    have h01_sub : ({0, 1} : Finset (Fin 3)) ⊆ C' := by
      intro y hy
      apply hC'closed.2
      rw [mem_consequentSet_iff]
      refine ⟨x, hx, ?_⟩
      fin_cases x <;> fin_cases y <;> simp at hx01 hy ⊢
    exact hC'sub.2 h01_sub
  have hT2 :
      IsTerminalClass (!![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)
        ({2} : Finset (Fin 3)) := by
    refine ⟨hC2, fun C' hC'sub hC'closed ↦ ?_⟩
    obtain ⟨x, hx⟩ := hC'closed.1
    have hx2 : x = 2 := Finset.mem_singleton.mp (hC'sub.1 hx)
    subst hx2
    exact hC'sub.2 (Finset.singleton_subset_iff.mpr hx)
  have hNotSIA := not_isSIA_of_disjoint_isClosedStateSet hStoch hC01 hC2 (by decide)
  exact ⟨hStoch, hT01, hT2, hNotSIA⟩

/-- **Example 4 (`\label{ex:higherGE}`, ll. 638–664)**:
$P_b \in \mathcal{T}_{\mathrm{B}}(2)$ and $Q_b \in \mathcal{T}_{\mathrm{B}}(3)$, yet $P_b Q_b$
has two disjoint terminal classes $\{1, 2\}$ and $\{3\}$ and is not SIA; hence the union
$\bigcup_{r=1}^3 \mathcal{T}_{\mathrm{B}}(r)$ is not a semigroup. -/
theorem ex_higherGE_union_fixedCoreBlockClass_not_semigroup :
    exHigherGEPb ∈ fixedCoreBlockClass 3 2 ∧
      exHigherGEQb ∈ fixedCoreBlockClass 3 3 ∧
      IsTerminalClass (exHigherGEPb * exHigherGEQb) ({0, 1} : Finset (Fin 3)) ∧
      IsTerminalClass (exHigherGEPb * exHigherGEQb) ({2} : Finset (Fin 3)) ∧
      ¬IsSIA (exHigherGEPb * exHigherGEQb) ∧
      ¬IsMatrixSemigroup (⋃ r ∈ Finset.Icc 1 3, fixedCoreBlockClass 3 r) := by
  have hPb := exHigherGEPb_mem_TB_and_not_isGE.1
  have hQb : exHigherGEQb ∈ fixedCoreBlockClass 3 3 := by
    rw [exHigherGEQb_def, fixedCoreBlockClass_self (by omega)]
    exact remSharpA2_mem_sarymsakovClass
  obtain ⟨_, hT01, hT2, hNotSIA⟩ := two_terminal_classes_block_diag exHigherGEPb_mul_Qb
  refine ⟨hPb, hQb, hT01, hT2, hNotSIA, fun hSemi ↦ ?_⟩
  have hPb_mem : exHigherGEPb ∈ ⋃ r ∈ Finset.Icc 1 3, fixedCoreBlockClass 3 r :=
    Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hPb
  have hQb_mem : exHigherGEQb ∈ ⋃ r ∈ Finset.Icc 1 3, fixedCoreBlockClass 3 r :=
    Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hQb
  have hProd := hSemi hPb_mem hQb_mem
  simp only [Set.mem_iUnion, exists_prop] at hProd
  obtain ⟨r, _, hr⟩ := hProd
  exact hNotSIA (isSIA_of_mem_fixedCoreBlockClass hr)

/-! ### 3. Remark 6: Common Ordering and Permutation Conjugation -/

/-- The conjugate class $\Pi^{\mathsf{T}} \mathcal{T}_{\mathrm{AS}} \Pi$ associated with a fixed
permutation $\sigma$ (with permutation matrix $\Pi = \sigma.\mathrm{permMatrix}\ \mathbb{R}$)
(Remark 6, l. 667). -/
def conjugateAlmostSarymsakovClass {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  (fun P : Matrix (Fin n) (Fin n) ℝ ↦ (σ.permMatrix ℝ)ᵀ * P * σ.permMatrix ℝ) ''
    almostSarymsakovClass n

/-- Definitional equation for `conjugateAlmostSarymsakovClass`. -/
theorem conjugateAlmostSarymsakovClass_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    conjugateAlmostSarymsakovClass σ =
      (fun P : Matrix (Fin n) (Fin n) ℝ ↦ (σ.permMatrix ℝ)ᵀ * P * σ.permMatrix ℝ) ''
        almostSarymsakovClass n := by rfl

/-- **Remark 6, Part 1 (`Common ordering`, l. 667)**:
For any fixed permutation matrix $\Pi$, the conjugate class
$\Pi^{\mathsf{T}} \mathcal{T}_{\mathrm{AS}} \Pi$ is a matrix semigroup. -/
theorem isMatrixSemigroup_conjugateAlmostSarymsakovClass {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsMatrixSemigroup (conjugateAlmostSarymsakovClass σ) := by
  rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
  refine ⟨P * Q, isMatrixSemigroup_almostSarymsakovClass n hP hQ, ?_⟩
  have horth : σ.permMatrix ℝ * (σ.permMatrix ℝ)ᵀ = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  calc (σ.permMatrix ℝ)ᵀ * (P * Q) * σ.permMatrix ℝ
      = (σ.permMatrix ℝ)ᵀ * P * 1 * Q * σ.permMatrix ℝ := by simp [Matrix.mul_assoc]
    _ = (σ.permMatrix ℝ)ᵀ * P * (σ.permMatrix ℝ * (σ.permMatrix ℝ)ᵀ) * Q * σ.permMatrix ℝ := by
        rw [horth]
    _ = ((σ.permMatrix ℝ)ᵀ * P * σ.permMatrix ℝ) * ((σ.permMatrix ℝ)ᵀ * Q * σ.permMatrix ℝ) := by
        simp [Matrix.mul_assoc]

/-- Matrix $B$ from Remark 6 (lines 676–680), which is almost Sarymsakov under the ordering
$(2, 3, 1)$. -/
noncomputable def remCommonOrderB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0;
     0, 0, 1;
     0, 0, 1]

/-- Definitional equation for `remCommonOrderB`. -/
theorem remCommonOrderB_def :
    remCommonOrderB =
      !![1 / 2, 1 / 2, 0;
         0, 0, 1;
         0, 0, 1] := by rfl

/-- The cyclic permutation corresponding to the state ordering $(2, 3, 1)$ (0-indexed:
$0 \mapsto 1, 1 \mapsto 2, 2 \mapsto 0$). -/
def remCommonOrderPerm : Equiv.Perm (Fin 3) where
  toFun i := match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
  invFun i := match i with
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- **Remark 6, Part 2 (`Common ordering`, ll. 667–691)**:
$A \in \mathcal{T}_{\mathrm{AS}}$ and $B \in \Pi^{\mathsf{T}} \mathcal{T}_{\mathrm{AS}} \Pi$
under the ordering $(2, 3, 1)$, yet $AB$ is not SIA. -/
theorem rem_commonOrdering_counterexample :
    remSharpA3 ∈ almostSarymsakovClass 3 ∧
      remCommonOrderB ∈ conjugateAlmostSarymsakovClass remCommonOrderPerm ∧
      remSharpA3 * remCommonOrderB =
        !![1 / 2, 1 / 2, 0;
           1 / 2, 1 / 2, 0;
           0, 0, 1] ∧
      ¬IsSIA (remSharpA3 * remCommonOrderB) := by
  have hA : remSharpA3 ∈ almostSarymsakovClass 3 :=
    mem_almostSarymsakovClass_iff.mpr
      ⟨2, ⟨by omega, by omega⟩, remSharpA3_mem_almostSarymsakovClassAt_two⟩
  let B' : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, 1, 0;
       0, 1, 0;
       1 / 2, 0, 1 / 2]
  have hB'_stoch : B' ∈ rowStochastic ℝ (Fin 3) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [B']
    · fin_cases i <;> simp [B', Fin.sum_univ_three]; norm_num
  have hB'_mem : B' ∈ almostSarymsakovClass 3 := by
    refine mem_almostSarymsakovClass_iff.mpr ⟨2, ⟨by omega, by omega⟩, ?_⟩
    rw [mem_almostSarymsakovClassAt_iff (by omega) (by omega),
      mem_nestedExpansionClassAt_iff (by omega) (by omega)]
    refine ⟨⟨hB'_stoch, ?_, ?_⟩, ?_⟩
    · refine isGR_of_isScrambling ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun i j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [leadingBlock_apply, B']
      · fin_cases i <;> exact ⟨1, by simp [leadingBlock_apply, B']⟩
      · fin_cases i <;> fin_cases j <;>
          exact ⟨1, by simp [leadingBlock_apply, B'], by simp [leadingBlock_apply, B']⟩
    · intro s hs
      have hs3 : s = 3 := by omega
      subst hs3
      have hlead : leadingBlock B' 3 hs.2 = B' := by ext i j; rfl
      rw [hlead]
      refine ⟨isRowAllowable_of_mem_rowStochastic hB'_stoch, fun I J hIJ hI hJ hDisj ↦ ?_⟩
      have hF0 : (1 : Fin 3) ∈ consequentSet B' {0} := by
        simp [mem_consequentSet_iff, B']
      have hF1 : (1 : Fin 3) ∈ consequentSet B' {1} := by
        simp [mem_consequentSet_iff, B']
      have hF2 : (0 : Fin 3) ∈ consequentSet B' {2} ∧ (2 : Fin 3) ∈ consequentSet B' {2} := by
        simp [mem_consequentSet_iff, B']
      have hMono : ∀ {x : Fin 3} {S : Finset (Fin 3)},
          x ∈ S → consequentSet B' {x} ⊆ consequentSet B' S :=
        fun hx ↦ consequentSet_mono B' (Finset.singleton_subset_iff.mpr hx)
      have h2_mem : (2 : Fin 3) ∈ I ∪ J := by
        by_contra h2not
        have hIsub : I ⊆ {0, 1} := by
          intro x hx
          fin_cases x
          · decide
          · decide
          · exact absurd (Finset.mem_union_left _ hx) h2not
        have hJsub : J ⊆ {0, 1} := by
          intro x hx
          fin_cases x
          · decide
          · decide
          · exact absurd (Finset.mem_union_right _ hx) h2not
        obtain ⟨i, hi⟩ := hI
        obtain ⟨j, hj⟩ := hJ
        have h1I : (1 : Fin 3) ∈ consequentSet B' I := by
          have hi01 := hIsub hi
          fin_cases i
          · exact hMono hi hF0
          · exact hMono hi hF1
          · simp at hi01
        have h1J : (1 : Fin 3) ∈ consequentSet B' J := by
          have hj01 := hJsub hj
          fin_cases j
          · exact hMono hj hF0
          · exact hMono hj hF1
          · simp at hj01
        exact Finset.disjoint_left.mp hDisj h1I h1J
      have h01_mem : (0 : Fin 3) ∈ I ∪ J ∨ (1 : Fin 3) ∈ I ∪ J := by
        rcases Finset.mem_union.mp h2_mem with h2I | h2J
        · obtain ⟨j, hj⟩ := hJ
          fin_cases j
          · exact Or.inl (Finset.mem_union_right _ hj)
          · exact Or.inr (Finset.mem_union_right _ hj)
          · exact absurd hj (Finset.disjoint_left.mp hIJ h2I)
        · obtain ⟨i, hi⟩ := hI
          fin_cases i
          · exact Or.inl (Finset.mem_union_left _ hi)
          · exact Or.inr (Finset.mem_union_left _ hi)
          · exact absurd hi (Finset.disjoint_right.mp hIJ h2J)
      have hFuniv : consequentSet B' I ∪ consequentSet B' J = Finset.univ := by
        rw [← consequentSet_union]
        ext k
        simp only [Finset.mem_univ, iff_true]
        fin_cases k
        · exact hMono h2_mem hF2.1
        · rcases h01_mem with h0 | h1
          · exact hMono h0 hF0
          · exact hMono h1 hF1
        · exact hMono h2_mem hF2.2
      rw [hFuniv, Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_univ _).trans (by simp)
    · refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i; fin_cases j <;> simp [lowerLeftBlock_apply, B']
      · fin_cases i; exact ⟨0, by simp [lowerLeftBlock_apply, B']⟩
  have hConj : (remCommonOrderPerm.permMatrix ℝ)ᵀ * B' * remCommonOrderPerm.permMatrix ℝ =
      remCommonOrderB := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, B', remCommonOrderB_def,
        Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, remCommonOrderPerm]
  have hProd : remSharpA3 * remCommonOrderB =
      !![1 / 2, 1 / 2, 0;
         1 / 2, 1 / 2, 0;
         0, 0, 1] := by
    ext i j
    rw [remSharpA3_eq_of]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, remCommonOrderB_def]; norm_num
  have hNotSIA := (two_terminal_classes_block_diag hProd).2.2.2
  exact ⟨hA, ⟨B', hB'_mem, hConj⟩, hProd, hNotSIA⟩

/-! ### 4. Remark 7: Non-Maximality of `\U(R)` -/

/-- **Remark 7, Case $R \in \mathcal{T}_0$ (`\label{rem:cxpm}`, l. 694)**:
If $R \in \mathcal{T}_0$, then $\mathcal{T}_0 = \mathcal{E}(R) = \mathcal{U}(R)$, and for
$n \ge 3$ all three are strictly contained in $\mathcal{T}_{\mathrm{AS}}$. -/
theorem rem_cxpm_of_mem_sarymsakovClass {n : ℕ} (hn : 3 ≤ n)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ SarymsakovClass n) :
    SarymsakovClass n = equalPatternClass R ∧
      equalPatternClass R = powerSupportUpperHull R ∧
      powerSupportUpperHull R ⊂ almostSarymsakovClass n := by
  have hKempty : nonSarymsakovPowers R = ∅ := by
    ext k
    simp only [mem_nonSarymsakovPowers_iff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hk1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    induction m with
    | zero => simpa using hR
    | succ m ih =>
      rw [pow_succ]
      exact isMatrixSemigroup_sarymsakovClass n (ih (Nat.le_add_left 1 m)) hR
  have hEU : equalPatternClass R = SarymsakovClass n := by
    rw [equalPatternClass_def, hKempty]
    simp
  have hU : powerSupportUpperHull R = SarymsakovClass n := by
    rw [thm_upper_finite_representation R, hKempty]
    simp
  exact ⟨hEU.symm, hEU.trans hU.symm,
    hU.symm ▸ sarymsakovClass_ssubset_almostSarymsakovClass_of_three_le hn⟩

/-- Matrix $\tilde{R}$ from Remark 7 (`\label{rem:cxpm}`, ll. 697–701; identical to `remSharpA3`).
-/
noncomputable def remCxpmRtilde : Matrix (Fin 3) (Fin 3) ℝ := remSharpA3

/-- Definitional equation for `remCxpmRtilde`. -/
theorem remCxpmRtilde_def : remCxpmRtilde = remSharpA3 := by rfl

/-- Properties of $\tilde{R}$ in Remark 7: $\tilde{R}$ is SIA, `GE`, not `GR`,
$\tilde{R}^2 \in \mathcal{T}_0$ (hence $K(\tilde{R}) = \{1\}$), and
$\tilde{R} \in \mathcal{T}_{\mathrm{AS}}(2)$. -/
theorem remCxpmRtilde_properties :
    IsSIA remCxpmRtilde ∧
      IsGE remCxpmRtilde ∧
      remCxpmRtilde ∉ SarymsakovClass 3 ∧
      remCxpmRtilde ^ 2 ∈ SarymsakovClass 3 ∧
      nonSarymsakovPowers remCxpmRtilde = {1} ∧
      remCxpmRtilde ∈ almostSarymsakovClassAt 3 2 := by
  have hTAS2 : remCxpmRtilde ∈ almostSarymsakovClassAt 3 2 :=
    remSharpA3_mem_almostSarymsakovClassAt_two
  have hStoch : remCxpmRtilde ∈ rowStochastic ℝ (Fin 3) :=
    mem_rowStochastic_of_mem_almostSarymsakovClassAt hTAS2
  have hTNE2 : remCxpmRtilde ∈ nestedExpansionClassAt 3 2 :=
    almostSarymsakovClassAt_subset_nestedExpansionClassAt 3 2 hTAS2
  have hGE : IsGE remCxpmRtilde := by
    have h3 := ((mem_nestedExpansionClassAt_iff (by omega) (by omega)).mp hTNE2).2.2 3
      ⟨by omega, le_rfl⟩
    have hlead : leadingBlock remCxpmRtilde 3 le_rfl = remCxpmRtilde := by ext i j; rfl
    exact hlead ▸ h3
  have hNotT0 : remCxpmRtilde ∉ SarymsakovClass 3 :=
    strictWitnessMatrix_notMem_sarymsakovClass (by omega)
  have hSIA : IsSIA remCxpmRtilde :=
    isSIA_of_mem_almostSarymsakovClass
      (mem_almostSarymsakovClass_iff.mpr ⟨2, ⟨by omega, by omega⟩, hTAS2⟩)
  have hSqScr : IsScrambling (remCxpmRtilde ^ 2) := by
    refine ⟨isRowAllowable_of_mem_rowStochastic (Submonoid.pow_mem _ hStoch 2), fun i j ↦ ?_⟩
    refine ⟨0, ?_, ?_⟩ <;>
    · rw [sq, remCxpmRtilde_def, remSharpA3_eq_of]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hSqT0 : remCxpmRtilde ^ 2 ∈ SarymsakovClass 3 :=
    ⟨Submonoid.pow_mem _ hStoch 2, isGR_of_isScrambling hSqScr⟩
  have hK : nonSarymsakovPowers remCxpmRtilde = {1} := by
    ext k
    simp only [mem_nonSarymsakovPowers_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hk1, hkNot⟩
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      rcases eq_or_lt_of_le hk2 with rfl | hkgt
      · exact hkNot hSqT0
      · have hk_eq : k = 2 + (k - 2) := by omega
        rw [hk_eq] at hkNot
        exact hkNot (pow_add_mem_sarymsakovClass_of_isGE hStoch hGE hSqT0 (by omega))
    · rintro rfl
      exact ⟨le_rfl, by simpa using hNotT0⟩
  exact ⟨hSIA, hGE, hNotT0, hSqT0, hK, hTAS2⟩

/-- For $\tilde{R}$, every stochastic matrix strictly support-dominating $\tilde{R}$ belongs to
$\mathcal{T}_0$, and therefore $\mathcal{E}(\tilde{R}) = \mathcal{U}(\tilde{R})$. -/
theorem equalPatternClass_eq_powerSupportUpperHull_remCxpmRtilde :
    equalPatternClass remCxpmRtilde = powerSupportUpperHull remCxpmRtilde := by
  have hProps := remCxpmRtilde_properties
  refine Set.Subset.antisymm (equalPatternClass_subset_powerSupportUpperHull _) ?_
  rw [thm_upper_finite_representation remCxpmRtilde, hProps.2.2.2.2.1]
  rintro P (hPT0 | hPmem)
  · exact mem_equalPatternClass_iff.mpr (Or.inl hPT0)
  · simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left, pow_one,
      mem_principalSupportUpper_iff] at hPmem
    obtain ⟨hPStoch, hDom⟩ := hPmem
    by_cases hEq : matrixSupport P = matrixSupport remCxpmRtilde
    · exact mem_equalPatternClass_iff.mpr
        (Or.inr ⟨1, by rw [hProps.2.2.2.2.1]; rfl, hPStoch, by simpa using hEq⟩)
    · refine mem_equalPatternClass_iff.mpr (Or.inl ⟨hPStoch, ?_⟩)
      have hStrict : ∃ i j : Fin 3, 0 < P i j ∧ ¬(0 < remCxpmRtilde i j) := by
        by_contra hno
        push Not at hno
        apply hEq
        ext ⟨i, j⟩
        simp only [mem_matrixSupport_iff]
        exact ⟨fun hPij ↦ hno i j hPij, supportDominates_iff.mp hDom i j⟩
      obtain ⟨i₀, j₀, hPij, hRij⟩ := hStrict
      have h00 : 0 < P 0 0 := supportDominates_iff.mp hDom 0 0 (by
        rw [remCxpmRtilde_def, remSharpA3_eq_of]; norm_num)
      have h10 : 0 < P 1 0 := supportDominates_iff.mp hDom 1 0 (by
        rw [remCxpmRtilde_def, remSharpA3_eq_of]; norm_num)
      have h21 : 0 < P 2 1 := supportDominates_iff.mp hDom 2 1 (by
        rw [remCxpmRtilde_def, remSharpA3_eq_of]; norm_num)
      have h22 : 0 < P 2 2 := supportDominates_iff.mp hDom 2 2 (by
        rw [remCxpmRtilde_def, remSharpA3_eq_of]; norm_num)
      refine ⟨isRowAllowable_of_mem_rowStochastic hPStoch, fun I J hIJ hI hJ hDisj ↦ ?_⟩
      have hMono : ∀ {x y : Fin 3} {S : Finset (Fin 3)},
          x ∈ S → 0 < P x y → y ∈ consequentSet P S :=
        fun {x _ _} hx hxy ↦ mem_consequentSet_iff.mpr ⟨x, hx, hxy⟩
      have h01_same : ¬((0 : Fin 3) ∈ I ∧ (1 : Fin 3) ∈ J) ∧
          ¬((1 : Fin 3) ∈ I ∧ (0 : Fin 3) ∈ J) :=
        ⟨fun ⟨h0I, h1J⟩ ↦ Finset.disjoint_left.mp hDisj (hMono h0I h00) (hMono h1J h10),
         fun ⟨h1I, h0J⟩ ↦ Finset.disjoint_left.mp hDisj (hMono h1I h10) (hMono h0J h00)⟩
      have hPair : (I ⊆ {0, 1} ∧ J = {2}) ∨ (J ⊆ {0, 1} ∧ I = {2}) := by
        by_cases h2I : (2 : Fin 3) ∈ I
        · right
          have h2J : (2 : Fin 3) ∉ J := Finset.disjoint_left.mp hIJ h2I
          have hJsub : J ⊆ {0, 1} := by
            intro x hx
            fin_cases x
            · decide
            · decide
            · exact absurd hx h2J
          obtain ⟨j, hj⟩ := hJ
          have hj01 : j = 0 ∨ j = 1 := by
            have := hJsub hj; fin_cases j <;> simp at this ⊢
          have h0I : (0 : Fin 3) ∉ I := fun h0I ↦ by
            rcases hj01 with rfl | rfl
            · exact Finset.disjoint_left.mp hIJ h0I hj
            · exact h01_same.1 ⟨h0I, hj⟩
          have h1I : (1 : Fin 3) ∉ I := fun h1I ↦ by
            rcases hj01 with rfl | rfl
            · exact h01_same.2 ⟨h1I, hj⟩
            · exact Finset.disjoint_left.mp hIJ h1I hj
          have hIeq : I = {2} := by
            ext x; fin_cases x <;> simp [h0I, h1I, h2I]
          exact ⟨hJsub, hIeq⟩
        · left
          have hIsub : I ⊆ {0, 1} := by
            intro x hx
            fin_cases x
            · decide
            · decide
            · exact absurd hx h2I
          obtain ⟨i, hi⟩ := hI
          have hi01 : i = 0 ∨ i = 1 := by
            have := hIsub hi; fin_cases i <;> simp at this ⊢
          have h0J : (0 : Fin 3) ∉ J := fun h0J ↦ by
            rcases hi01 with rfl | rfl
            · exact Finset.disjoint_left.mp hIJ hi h0J
            · exact h01_same.2 ⟨hi, h0J⟩
          have h1J : (1 : Fin 3) ∉ J := fun h1J ↦ by
            rcases hi01 with rfl | rfl
            · exact h01_same.1 ⟨hi, h1J⟩
            · exact Finset.disjoint_left.mp hIJ hi h1J
          have h2J : (2 : Fin 3) ∈ J := by
            obtain ⟨j, hj⟩ := hJ
            fin_cases j
            · exact absurd hj h0J
            · exact absurd hj h1J
            · exact hj
          have hJeq : J = {2} := by
            ext x; fin_cases x <;> simp [h0J, h1J, h2J]
          exact ⟨hIsub, hJeq⟩
      have hFuniv : consequentSet P I ∪ consequentSet P J = Finset.univ := by
        rw [← consequentSet_union]
        ext k
        simp only [Finset.mem_univ, iff_true]
        rcases hPair with ⟨hIsub, hJeq⟩ | ⟨hJsub, hIeq⟩
        · fin_cases k
          · obtain ⟨i, hi⟩ := hI
            have := hIsub hi; fin_cases i <;> simp at this
            · exact hMono (Finset.mem_union_left _ hi) h00
            · exact hMono (Finset.mem_union_left _ hi) h10
          · exact hMono (Finset.mem_union_right _ (hJeq ▸ Finset.mem_singleton_self 2)) h21
          · exact hMono (Finset.mem_union_right _ (hJeq ▸ Finset.mem_singleton_self 2)) h22
        · fin_cases k
          · obtain ⟨j, hj⟩ := hJ
            have := hJsub hj; fin_cases j <;> simp at this
            · exact hMono (Finset.mem_union_right _ hj) h00
            · exact hMono (Finset.mem_union_right _ hj) h10
          · exact hMono (Finset.mem_union_left _ (hIeq ▸ Finset.mem_singleton_self 2)) h21
          · exact hMono (Finset.mem_union_left _ (hIeq ▸ Finset.mem_singleton_self 2)) h22
      rw [hFuniv, Finset.card_univ, Fintype.card_fin]
      by_cases hcard3 : (I ∪ J).card < 3
      · exact hcard3
      · exfalso
        have hIUJ : I ∪ J = Finset.univ := Finset.eq_univ_of_card _ (by
          have hle := Finset.card_le_univ (I ∪ J)
          rw [Fintype.card_fin] at hle ⊢
          omega)
        have hCases : (I = {0, 1} ∧ J = {2}) ∨ (J = {0, 1} ∧ I = {2}) := by
          rcases hPair with ⟨hIsub, hJeq⟩ | ⟨hJsub, hIeq⟩
          · left; refine ⟨?_, hJeq⟩
            ext x; fin_cases x
            · have := hIUJ ▸ Finset.mem_univ (0 : Fin 3)
              simp [hJeq] at this; simp [this]
            · have := hIUJ ▸ Finset.mem_univ (1 : Fin 3)
              simp [hJeq] at this; simp [this]
            · simp [show (2 : Fin 3) ∉ I from fun h ↦ by
                have := hIsub h; simp at this]
          · right; refine ⟨?_, hIeq⟩
            ext x; fin_cases x
            · have := hIUJ ▸ Finset.mem_univ (0 : Fin 3)
              simp [hIeq] at this; simp [this]
            · have := hIUJ ▸ Finset.mem_univ (1 : Fin 3)
              simp [hIeq] at this; simp [this]
            · simp [show (2 : Fin 3) ∉ J from fun h ↦ by
                have := hJsub h; simp at this]
        rw [remCxpmRtilde_def, remSharpA3_eq_of] at hRij
        fin_cases i₀ <;> fin_cases j₀ <;> norm_num at hRij
        · rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.disjoint_left.mp hDisj (hMono (by decide) hPij) (hMono (by decide) h21)
          · exact Finset.disjoint_left.mp hDisj (hMono (by decide) h21) (hMono (by decide) hPij)
        · rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.disjoint_left.mp hDisj (hMono (by decide) hPij) (hMono (by decide) h22)
          · exact Finset.disjoint_left.mp hDisj (hMono (by decide) h22) (hMono (by decide) hPij)
        · rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.disjoint_left.mp hDisj (hMono (by decide) hPij) (hMono (by decide) h21)
          · exact Finset.disjoint_left.mp hDisj (hMono (by decide) h21) (hMono (by decide) hPij)
        · rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.disjoint_left.mp hDisj (hMono (by decide) hPij) (hMono (by decide) h22)
          · exact Finset.disjoint_left.mp hDisj (hMono (by decide) h22) (hMono (by decide) hPij)
        · rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.disjoint_left.mp hDisj (hMono (by decide) h00) (hMono (by decide) hPij)
          · exact Finset.disjoint_left.mp hDisj (hMono (by decide) hPij) (hMono (by decide) h00)

/-- Disproof of the literal typo $\mathcal{E}(R) = \mathcal{U}(R)$ in Remark 7
(`paper_A_sarymsakov_TAC_almost_semigroup_emphasis.tex:704`) for $R$ of Equation (18), paired
with the repaired chain
$\mathcal{T}_0 \subsetneq \mathcal{E}(R) \subsetneq \mathcal{U}(R) \subsetneq
\mathcal{T}_{\mathrm{AS}}$ and the matching chain for $\tilde{R}$,
$\mathcal{T}_0 \subsetneq \mathcal{E}(\tilde{R}) = \mathcal{U}(\tilde{R}) \subsetneq
\mathcal{T}_{\mathrm{AS}}$. -/
theorem rem_cxpm_nonmaximality :
    equalPatternClass exUpperR ≠ powerSupportUpperHull exUpperR ∧
      SarymsakovClass 3 ⊂ equalPatternClass exUpperR ∧
      equalPatternClass exUpperR ⊂ powerSupportUpperHull exUpperR ∧
      powerSupportUpperHull exUpperR ⊂ almostSarymsakovClass 3 ∧
      SarymsakovClass 3 ⊂ equalPatternClass remCxpmRtilde ∧
      equalPatternClass remCxpmRtilde = powerSupportUpperHull remCxpmRtilde ∧
      powerSupportUpperHull remCxpmRtilde ⊂ almostSarymsakovClass 3 := by
  have hEneU : equalPatternClass exUpperR ≠ powerSupportUpperHull exUpperR := fun h ↦
    exUpperP_not_mem_equalPatternClass (h ▸ exUpperP_mem_powerSupportUpperHull)
  have hT0_lt_ER : SarymsakovClass 3 ⊂ equalPatternClass exUpperR := by
    refine ⟨fun P hP ↦ mem_equalPatternClass_iff.mpr (Or.inl hP), fun hsub ↦ ?_⟩
    have hRmem : exUpperR ∈ equalPatternClass exUpperR :=
      mem_equalPatternClass_iff.mpr
        (Or.inr ⟨1, by rw [nonSarymsakovPowers_exUpperR]; rfl, exUpperR_mem_rowStochastic,
          by simp⟩)
    exact exUpperR_not_mem_sarymsakovClass (hsub hRmem)
  have hUR_sub_TAS : powerSupportUpperHull exUpperR ⊆ almostSarymsakovClass 3 := by
    rw [thm_upper_finite_representation exUpperR, nonSarymsakovPowers_exUpperR]
    rintro P (hPT0 | hPmem)
    · exact sarymsakovClass_subset_almostSarymsakovClass (by omega) hPT0
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left, pow_one,
        mem_principalSupportUpper_iff] at hPmem
      exact mem_almostSarymsakovClass_iff.mpr ⟨2, ⟨by omega, by omega⟩,
        supportUpward_almostSarymsakovClassAt remSharpA1_mem_almostSarymsakovClassAt_two
          hPmem.1 hPmem.2⟩
  have hRtilde_not_UR : remCxpmRtilde ∉ powerSupportUpperHull exUpperR := by
    rw [thm_upper_finite_representation exUpperR, nonSarymsakovPowers_exUpperR]
    rintro (hT0 | hmem)
    · exact remCxpmRtilde_properties.2.2.1 hT0
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left, pow_one,
        mem_principalSupportUpper_iff] at hmem
      have hpos : 0 < remCxpmRtilde 1 1 :=
        supportDominates_iff.mp hmem.2 1 1 (by simp [exUpperR_def])
      rw [remCxpmRtilde_def, remSharpA3_eq_of] at hpos
      norm_num at hpos
  have hUR_lt_TAS : powerSupportUpperHull exUpperR ⊂ almostSarymsakovClass 3 :=
    ⟨hUR_sub_TAS, fun hsub ↦ hRtilde_not_UR (hsub (mem_almostSarymsakovClass_iff.mpr
      ⟨2, ⟨by omega, by omega⟩, remCxpmRtilde_properties.2.2.2.2.2⟩))⟩
  have hProps := remCxpmRtilde_properties
  have hStochRt : remCxpmRtilde ∈ rowStochastic ℝ (Fin 3) :=
    mem_rowStochastic_of_mem_almostSarymsakovClassAt hProps.2.2.2.2.2
  have hT0_lt_ERt : SarymsakovClass 3 ⊂ equalPatternClass remCxpmRtilde := by
    refine ⟨fun P hP ↦ mem_equalPatternClass_iff.mpr (Or.inl hP), fun hsub ↦ ?_⟩
    have hRtmem : remCxpmRtilde ∈ equalPatternClass remCxpmRtilde :=
      mem_equalPatternClass_iff.mpr
        (Or.inr ⟨1, by rw [hProps.2.2.2.2.1]; rfl, hStochRt, by simp⟩)
    exact hProps.2.2.1 (hsub hRtmem)
  have hURt_sub_TAS : powerSupportUpperHull remCxpmRtilde ⊆ almostSarymsakovClass 3 := by
    rw [thm_upper_finite_representation remCxpmRtilde, hProps.2.2.2.2.1]
    rintro P (hPT0 | hPmem)
    · exact sarymsakovClass_subset_almostSarymsakovClass (by omega) hPT0
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left, pow_one,
        mem_principalSupportUpper_iff] at hPmem
      exact mem_almostSarymsakovClass_iff.mpr ⟨2, ⟨by omega, by omega⟩,
        supportUpward_almostSarymsakovClassAt hProps.2.2.2.2.2 hPmem.1 hPmem.2⟩
  have hR_not_URt : exUpperR ∉ powerSupportUpperHull remCxpmRtilde := by
    rw [thm_upper_finite_representation remCxpmRtilde, hProps.2.2.2.2.1]
    rintro (hT0 | hmem)
    · exact exUpperR_not_mem_sarymsakovClass hT0
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left, pow_one,
        mem_principalSupportUpper_iff] at hmem
      have hpos : 0 < exUpperR 2 2 :=
        supportDominates_iff.mp hmem.2 2 2 (by
          rw [remCxpmRtilde_def, remSharpA3_eq_of]; norm_num)
      simp [exUpperR_def] at hpos
  have hURt_lt_TAS : powerSupportUpperHull remCxpmRtilde ⊂ almostSarymsakovClass 3 :=
    ⟨hURt_sub_TAS, fun hsub ↦ hR_not_URt (hsub (mem_almostSarymsakovClass_iff.mpr
      ⟨2, ⟨by omega, by omega⟩, remSharpA1_mem_almostSarymsakovClassAt_two⟩))⟩
  exact ⟨hEneU, hT0_lt_ER, equalPatternClass_ssubset_powerSupportUpperHull_exUpperR, hUR_lt_TAS,
    hT0_lt_ERt, equalPatternClass_eq_powerSupportUpperHull_remCxpmRtilde, hURt_lt_TAS⟩

/-! ### 5. Section VI: Relations Among the Classes (Table I, ll. 708–736) -/

/-- The rank-one stochastic matrix $\mathbf{1} e_{j_0}^{\mathsf{T}}$ whose column $j_0$ is all
ones and all other columns are zero (Section VI, l. 733). -/
def rankOneColMatrix (n : ℕ) (j₀ : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ j ↦ if j = j₀ then 1 else 0

/-- Definitional equation for `rankOneColMatrix`. -/
theorem rankOneColMatrix_def (n : ℕ) (j₀ : Fin n) :
    rankOneColMatrix n j₀ = Matrix.of fun _ j ↦ if j = j₀ then 1 else 0 := by rfl

/-- Entrywise evaluation of `rankOneColMatrix`. -/
@[simp]
theorem rankOneColMatrix_apply (n : ℕ) (j₀ i j : Fin n) :
    rankOneColMatrix n j₀ i j = if j = j₀ then 1 else 0 := by rfl

/-- `rankOneColMatrix n j₀` is scrambling and hence belongs to $\mathcal{T}_0$. -/
theorem rankOneColMatrix_mem_sarymsakovClass (n : ℕ) (j₀ : Fin n) :
    rankOneColMatrix n j₀ ∈ SarymsakovClass n := by
  have hStoch : rankOneColMatrix n j₀ ∈ rowStochastic ℝ (Fin n) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun _ j ↦ by by_cases h : j = j₀ <;> simp [h],
      fun _ ↦ by simp⟩
  exact ⟨hStoch, isGR_of_isScrambling
    ⟨isRowAllowable_of_mem_rowStochastic hStoch, fun _ _ ↦ ⟨j₀, by simp, by simp⟩⟩⟩

/-- The Section VI incomparability witness matrix for $2 \le r < n$ (l. 733):
the first $r$ rows equal $e_1^{\mathsf{T}}$ (column $0$), and each remaining row $i \ge r$ equals
$(e_2 + e_i)^{\mathsf{T}} / 2$ (columns $1$ and $i$). -/
noncomputable def incomparableCoreMatrix (n r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < r then
      if j.1 = 0 then 1 else 0
    else
      if j.1 = 1 then 1 / 2 else if j = i then 1 / 2 else 0

/-- Definitional equation for `incomparableCoreMatrix`. -/
theorem incomparableCoreMatrix_def (n r : ℕ) :
    incomparableCoreMatrix n r =
      Matrix.of fun i j ↦
        if i.1 < r then
          if j.1 = 0 then 1 else 0
        else
          if j.1 = 1 then 1 / 2 else if j = i then 1 / 2 else 0 := by rfl

/-- Entrywise evaluation of `incomparableCoreMatrix`. -/
@[simp]
theorem incomparableCoreMatrix_apply (n r : ℕ) (i j : Fin n) :
    incomparableCoreMatrix n r i j =
      if i.1 < r then
        if j.1 = 0 then 1 else 0
      else
        if j.1 = 1 then 1 / 2 else if j = i then 1 / 2 else 0 := by rfl

/-- **Section VI / Table I (l. 723, l. 733)**:
For $n \ge 2$, $\mathcal{T}_{\mathrm{B}}(1) \subsetneq \mathcal{T}_0$, witnessed by
$\mathbf{1} e_2^{\mathsf{T}} \in \mathcal{T}_0 \setminus \mathcal{T}_{\mathrm{B}}(1)$. -/
theorem fixedCoreBlockClass_one_ssubset_sarymsakovClass {n : ℕ} (hn : 2 ≤ n) :
    fixedCoreBlockClass n 1 ⊂ SarymsakovClass n := by
  refine ⟨fun P hP ↦ ?_, fun hsub ↦ ?_⟩
  · have hmem : P ∈ prodSet (fixedCoreBlockClass n 1) (fixedCoreHorizon n 1) := by
      have h1 : fixedCoreHorizon n 1 = 1 := Nat.min_eq_left (by omega)
      rw [h1]
      exact ⟨[P], rfl, by simp [hP], by simp⟩
    exact mem_sarymsakovClass_of_mem_scramblingStochasticClass
      (prodSet_fixedCoreBlockClass_subset_scrambling hn le_rfl (by omega) hmem)
  · have hM := hsub (rankOneColMatrix_mem_sarymsakovClass n ⟨1, by omega⟩)
    rw [mem_fixedCoreBlockClass_iff le_rfl (by omega)] at hM
    obtain ⟨j, hj⟩ := hM.2.1.1.2 ⟨0, by omega⟩
    have hj0 : j.1 = 0 := by omega
    simp only [leadingBlock_apply, rankOneColMatrix_apply] at hj
    rw [ite_eq_right (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] at hj
    exact lt_irrefl _ hj

/-- **Section VI / Table I (ll. 724–725, l. 733)**:
For $2 \le r < n$, $\mathcal{T}_{\mathrm{B}}(r)$ and $\mathcal{T}_0$ are incomparable:
$\mathbf{1} e_{r+1}^{\mathsf{T}} \in \mathcal{T}_0 \setminus \mathcal{T}_{\mathrm{B}}(r)$ and
`incomparableCoreMatrix n r` $\in \mathcal{T}_{\mathrm{B}}(r) \setminus \mathcal{T}_0$. -/
theorem fixedCoreBlockClass_incomparable_sarymsakovClass {n r : ℕ}
    (hr2 : 2 ≤ r) (hrlt : r < n) :
    ¬(SarymsakovClass n ⊆ fixedCoreBlockClass n r) ∧
      ¬(fixedCoreBlockClass n r ⊆ SarymsakovClass n) := by
  constructor
  · intro hsub
    have hM := hsub (rankOneColMatrix_mem_sarymsakovClass n ⟨r, hrlt⟩)
    rw [mem_fixedCoreBlockClass_iff (by omega) (by omega)] at hM
    obtain ⟨j, hj⟩ := hM.2.1.1.2 ⟨0, by omega⟩
    have hne : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨r, hrlt⟩ := by
      intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt j.2 this
    simp [leadingBlock_apply, rankOneColMatrix_apply, hne] at hj
  · intro hsub
    have hStoch : incomparableCoreMatrix n r ∈ rowStochastic ℝ (Fin n) := by
      rw [mem_rowStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · simp only [incomparableCoreMatrix_apply]
        split_ifs <;> norm_num
      · by_cases hi : i.1 < r
        · have hfn : (fun j : Fin n ↦ incomparableCoreMatrix n r i j) =
              fun j ↦ if j = ⟨0, by omega⟩ then (1 : ℝ) else 0 := by
            ext j
            simp only [incomparableCoreMatrix_apply, hi, ↓reduceIte, Fin.ext_iff]
          rw [hfn, Finset.sum_ite_eq']
          simp
        · have h1ne : (⟨1, by omega⟩ : Fin n) ≠ i := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hfn : (fun j : Fin n ↦ incomparableCoreMatrix n r i j) =
              fun j ↦ (if j = ⟨1, by omega⟩ then (1 / 2 : ℝ) else 0) +
                (if j = i then (1 / 2 : ℝ) else 0) := by
            ext j
            simp only [incomparableCoreMatrix_apply, hi, ↓reduceIte]
            by_cases hj1 : j = ⟨1, by omega⟩
            · subst hj1; simp [h1ne]
            · have hj1' : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
              by_cases hji : j = i
              · subst hji; simp [hj1, hj1']
              · simp [hj1, hj1', hji]
          rw [hfn, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp; norm_num
    have hTB : incomparableCoreMatrix n r ∈ fixedCoreBlockClass n r := by
      rw [mem_fixedCoreBlockClass_iff (by omega) (by omega)]
      refine ⟨hStoch, ?_, ?_⟩
      · refine isGR_of_isScrambling ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun i j ↦ ?_⟩
        · exact nonneg_of_mem_rowStochastic hStoch
        · exact ⟨⟨0, by omega⟩, by simp [leadingBlock_apply, i.2]⟩
        · exact ⟨⟨0, by omega⟩, by simp [leadingBlock_apply, i.2],
            by simp [leadingBlock_apply, j.2]⟩
      · refine ⟨fun i j ↦ nonneg_of_mem_rowStochastic hStoch, fun i ↦ ?_⟩
        refine ⟨⟨1, by omega⟩, ?_⟩
        have hge : ¬(r + i.1 < r) := by omega
        simp [lowerLeftBlock_apply, hge]
    have hT0 := hsub hTB
    let I : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    let J : Finset (Fin n) := {⟨r, hrlt⟩}
    have hFI : consequentSet (incomparableCoreMatrix n r) I = {⟨0, by omega⟩} := by
      ext j
      simp only [mem_consequentSet_iff, Finset.mem_insert, Finset.mem_singleton, I]
      constructor
      · rintro ⟨i, rfl | rfl, hij⟩
        · have hlt : (0 : ℕ) < r := by omega
          simp only [incomparableCoreMatrix_apply, hlt, ↓reduceIte] at hij
          by_cases hj0 : j.1 = 0
          · exact Fin.ext hj0
          · simp [hj0] at hij
        · have hlt : (1 : ℕ) < r := by omega
          simp only [incomparableCoreMatrix_apply, hlt, ↓reduceIte] at hij
          by_cases hj0 : j.1 = 0
          · exact Fin.ext hj0
          · simp [hj0] at hij
      · rintro rfl
        refine ⟨⟨0, by omega⟩, Or.inl rfl, ?_⟩
        have hlt : (0 : ℕ) < r := by omega
        simp [incomparableCoreMatrix_apply, hlt]
    have hFJ : consequentSet (incomparableCoreMatrix n r) J = {⟨1, by omega⟩, ⟨r, hrlt⟩} := by
      ext j
      simp only [mem_consequentSet_iff, Finset.mem_insert, Finset.mem_singleton, J]
      constructor
      · rintro ⟨i, rfl, hij⟩
        have hge : ¬(r < r) := Nat.lt_irrefl r
        simp only [incomparableCoreMatrix_apply, hge, ↓reduceIte] at hij
        by_cases hj1 : j.1 = 1
        · exact Or.inl (Fin.ext hj1)
        · simp only [hj1, ↓reduceIte] at hij
          by_cases hjr : j = ⟨r, hrlt⟩
          · exact Or.inr hjr
          · simp [hjr] at hij
      · rintro (rfl | rfl)
        · refine ⟨⟨r, hrlt⟩, rfl, ?_⟩
          simp [incomparableCoreMatrix_apply]
        · refine ⟨⟨r, hrlt⟩, rfl, ?_⟩
          have hr1 : r ≠ 1 := by omega
          simp [incomparableCoreMatrix_apply, hr1]
    have hIJ : Disjoint I J := by
      rw [Finset.disjoint_left]
      intro x hxI hxJ
      simp only [I, J, Finset.mem_insert, Finset.mem_singleton] at hxI hxJ
      rcases hxI with rfl | rfl <;> (have := congrArg Fin.val hxJ; dsimp at this; omega)
    have hFDisj : Disjoint (consequentSet (incomparableCoreMatrix n r) I)
        (consequentSet (incomparableCoreMatrix n r) J) := by
      rw [hFI, hFJ, Finset.disjoint_left]
      intro x hxI hxJ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxI hxJ
      subst hxI
      rcases hxJ with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
    have hcard := hT0.2.2 I J hIJ ⟨⟨0, by omega⟩, by simp [I]⟩ ⟨⟨r, hrlt⟩, by simp [J]⟩ hFDisj
    rw [hFI, hFJ] at hcard
    have hcardIJ : (I ∪ J).card = 3 := by
      rw [Finset.card_union_of_disjoint hIJ]
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [I, J, h01]
    have hcardF : (({⟨0, by omega⟩} : Finset (Fin n)) ∪ {⟨1, by omega⟩, ⟨r, hrlt⟩}).card = 3 := by
      have hd : Disjoint ({⟨0, by omega⟩} : Finset (Fin n)) {⟨1, by omega⟩, ⟨r, hrlt⟩} := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        subst hx1
        rcases hx2 with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
      rw [Finset.card_union_of_disjoint hd]
      have h1r : (⟨1, by omega⟩ : Fin n) ≠ ⟨r, hrlt⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [h1r]
    omega

/-- **Section VI / Table I (l. 727, l. 735)**:
For $n \ge 2$, $\mathcal{T}_0 \subsetneq \mathcal{T}_{\mathrm{NE}}$, witnessed by the identity
matrix $I_n \in \mathcal{T}_{\mathrm{NE}}(1) \setminus \mathcal{T}_0$ (which is not SIA). -/
theorem sarymsakovClass_ssubset_nestedExpansionClass {n : ℕ} (hn : 2 ≤ n) :
    SarymsakovClass n ⊂ nestedExpansionClass n ∧
      (1 : Matrix (Fin n) (Fin n) ℝ) ∈ nestedExpansionClassAt n 1 ∧
      ¬IsSIA (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have hSub : SarymsakovClass n ⊆ nestedExpansionClass n := by
    intro P hP
    refine mem_nestedExpansionClass_iff.mpr ⟨n, ⟨by omega, le_rfl⟩, ?_⟩
    rw [nestedExpansionClassAt_self (by omega)]
    exact hP
  have hOneTNE1 : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ nestedExpansionClassAt n 1 :=
    one_mem_nestedExpansionClassAt_one (by omega)
  have hOneTNE : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ nestedExpansionClass n :=
    mem_nestedExpansionClass_iff.mpr ⟨1, ⟨le_rfl, by omega⟩, hOneTNE1⟩
  have hOneNotSIA : ¬IsSIA (1 : Matrix (Fin n) (Fin n) ℝ) :=
    (not_isScrambling_and_not_isSIA_one_of_two_le hn).2.1
  have hOneNotT0 : (1 : Matrix (Fin n) (Fin n) ℝ) ∉ SarymsakovClass n := fun hT0 ↦
    hOneNotSIA (isSIA_of_mem_sarymsakovClass hT0)
  exact ⟨⟨hSub, fun h ↦ hOneNotT0 (h hOneTNE)⟩, hOneTNE1, hOneNotSIA⟩

end Papers.arxiv_2609_05050
