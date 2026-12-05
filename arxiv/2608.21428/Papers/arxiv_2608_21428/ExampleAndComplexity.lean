module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syed Asad Shah, A. Yavuz Oruc, "On the
   Reachability Problem in Quantum Petri Nets", arXiv:2608.21428,
   https://arxiv.org/abs/2608.21428. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_21428.Algorithm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section II & IV Examples, Joint Non-Vacuity, and Section V Complexity Analysis

Formalizes the concrete examples of Sections II and IV (`main.tex:87-120, 320-900`, Tables 1–4,
Figures 3–4, and Appendix A Listing 1) and the space/time complexity analysis of Section V
(`main.tex:903-960`) of Shah and Oruc, *On the Reachability Problem in Quantum Petri Nets*
(`arXiv:2608.21428`).

## Formalization note on Section V search-space size

Section V (`main.tex:926`) asserts that the size $N$ of the computational search space generated
during Phase I satisfies $N \le \binom{n + m - 1}{m - 1}$. Because the $p$ ancillary transition
registers $\alpha_1, \dots, \alpha_p$ remain entangled with the marking register and are not
uncomputed, every assignment $\vec\alpha \in (\mathrm{Fin}\,K)^p$ (where
$K = 2^{\lceil\log_2(k+1)\rceil}$) yields a distinct computational basis state in the support of
$\lvert\Psi_p\rangle$, so $N_{\mathrm{Phase\,I}} = K^p$. This module proves:
* `Papers.arxiv_2608_21428.exampleNet_phaseI_support_gt_maxMarkings`: on the paper's own
  Section IV QPN ($m = 5, n = 3, k = 3, p = 3$), $N_{\mathrm{Phase\,I}} = 64 > 35 = \binom{7}{4}$.
* `Papers.arxiv_2608_21428.phaseI_support_gt_maxMarkings_at_depth_bound`: for every conservative
  QPN at the Definition 3 depth bound $p = L = \binom{n + m - 1}{m - 1}$,
  $N_{\mathrm{Phase\,I}} = K^L \ge 2^L > L$.
* `Papers.arxiv_2608_21428.algorithm1_totalGateCost_bound`: the sharp true complexity bound
  $O(\sqrt{K^p / M_{\mathrm{sol}}}\, p k m \log n)$ in terms of the actual Phase-I support size
  $N_{\mathrm{Phase\,I}} = K^p$.

## Main definitions

* `Papers.arxiv_2608_21428.fig1TokenMarking`, `Papers.arxiv_2608_21428.fig1QubitAssignment`:
  Section II introductory example (`main.tex:87-120`).
* `Papers.arxiv_2608_21428.exampleNet` and `Papers.arxiv_2608_21428.exampleInitMarking`:
  the 5-place, 3-transition, 7-arc, 3-token QPN of Section IV (`main.tex:330-341, 1079-1129`).
* `Papers.arxiv_2608_21428.phaseIGateCost`, `Papers.arxiv_2608_21428.phaseIIGateCost`, and
  `Papers.arxiv_2608_21428.totalGateCost`: gate-cost model from Section V (`main.tex:923-954`).

## Main results

* `Papers.arxiv_2608_21428.exampleNet_table4_counts`: verifies all 7 Table 4 (`main.tex:620-784`)
  branch multiplicities (`27, 19, 7, 7, 1, 2, 1`, summing to `64 = 4^3`).
* `Papers.arxiv_2608_21428.exampleNet_reachable_targets` and
  `Papers.arxiv_2608_21428.exampleNet_unreachable_targets`: verifies all 6 reachable targets
  (Figure 3) and all 6 unreachable targets (Figure 4) plus `(2,1,1,0,0)`.
* `Papers.arxiv_2608_21428.exampleNet_literalTransition_not_unitary`: concrete Section IV
  counterexample to Footnote 4's literal formula (`main.tex:192-196`).
* `Papers.arxiv_2608_21428.exampleNet_algorithm1_witness`: joint non-vacuity witness instantiating
  Definition 3, Lemma 1, and Theorem 1 on `exampleNet`.
* `Papers.arxiv_2608_21428.totalQubits_le_log_bound`: Section V space complexity
  $O(m \log n + p \log k + p)$.
* `Papers.arxiv_2608_21428.exampleNet_phaseI_support_gt_maxMarkings` and
  `Papers.arxiv_2608_21428.phaseI_support_gt_maxMarkings_at_depth_bound`: refutation of
  $N \le \binom{n + m - 1}{m - 1}$ (`main.tex:926`).
* `Papers.arxiv_2608_21428.algorithm1_totalGateCost_bound`: sharp Section V time complexity bound
  in terms of $N_{\mathrm{Phase\,I}} = K^p$.
-/

public section

namespace Papers.arxiv_2608_21428

open Finset Cslib.Quantum

section SectionIIExample

/-- Initial token marking $\mu_0$ of Section II Figure 1 (`main.tex:97-102`):
$\mu_0(P_1) = \{d_1, d_2, d_3\}$, $\mu_0(P_2) = \{d_4\}$, $\mu_0(P_3) = \emptyset$,
$\mu_0(P_4) = \emptyset$. -/
def fig1TokenMarking : TokenMarking (Fin 4) (Fin 4)
  | ⟨0, _⟩ => {0, 1, 2}
  | ⟨1, _⟩ => {3}
  | ⟨2, _⟩ => ∅
  | ⟨3, _⟩ => ∅

/-- `fig1TokenMarking` partitions the 4 $q$-tokens across the 4 places. -/
theorem fig1TokenMarking_isPartition : IsPartitionMarking fig1TokenMarking := by
  rw [isPartitionMarking_iff]
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  · decide

/-- Two-qubit computational basis state assignment $v_0$ of Section II (`main.tex:105-120`):
$d_1 = \lvert 00\rangle$, $d_2 = \lvert 10\rangle$, $d_3 = \lvert 00\rangle$,
$d_4 = \lvert 01\rangle$. -/
noncomputable def fig1QubitAssignment : QubitAssignment (Fin 4) (Fin 4) 2 fig1TokenMarking where
  state _ d _ :=
    match d with
    | ⟨0, _⟩ => ket ![false, false]
    | ⟨1, _⟩ => ket ![true, false]
    | ⟨2, _⟩ => ket ![false, false]
    | ⟨3, _⟩ => ket ![false, true]
  norm_state _ d _ := by
    fin_cases d <;> exact norm_ket _

end SectionIIExample

section SectionIVExample

/-- The 7 directed weighted arcs of the Section IV QPN (Figure 2, `main.tex:330-341`, Appendix A
Listing 1 `main.tex:1091-1125`):
* $T_1$ (`0`): $P_1 \xrightarrow{1} T_1$, $P_2 \xrightarrow{1} T_1$, $T_1 \xrightarrow{2} P_3$;
* $T_2$ (`1`): $P_3 \xrightarrow{1} T_2$, $T_2 \xrightarrow{1} P_4$;
* $T_3$ (`2`): $P_3 \xrightarrow{1} T_3$, $T_3 \xrightarrow{1} P_5$. -/
def exampleArcs : Finset (Arc (Fin 5) (Fin 3)) :=
  { Arc.incoming 0 0 1, Arc.incoming 1 0 1, Arc.outgoing 0 2 2,
    Arc.incoming 2 1 1, Arc.outgoing 1 3 1,
    Arc.incoming 2 2 1, Arc.outgoing 2 4 1 }

/-- The 5-place, 3-transition, 7-arc QPN of Section IV (`main.tex:330-341`). -/
def exampleNet : QPNNet (Fin 5) (Fin 3) where
  nonemptyPlace := ⟨0⟩
  nonemptyTrans := ⟨0⟩
  arcs := exampleArcs
  arcs_nonempty := ⟨Arc.incoming 0 0 1, by simp [exampleArcs]⟩

/-- The Section IV QPN has exactly $z = 7$ directed arcs (`main.tex:333`). -/
theorem exampleNet_arcs_card : exampleNet.arcs.card = 7 := by
  simp [exampleNet, exampleArcs]

/-- Initial cardinality marking $\mu_0 = (2, 1, 0, 0, 0)$ of Section IV (Table 1,
`main.tex:375-380, 454`). -/
def exampleInitMarking : Fin 5 → ℕ := ![2, 1, 0, 0, 0]

/-- `exampleInitMarking` has total token count $n = 3$. -/
theorem exampleInitMarking_sum : ∑ p : Fin 5, exampleInitMarking p = 3 := by
  decide

/-- Every place count of `exampleInitMarking` is at most `3`. -/
theorem exampleInitMarking_le : ∀ p : Fin 5, exampleInitMarking p ≤ 3 := by
  intro p
  fin_cases p <;> decide

private theorem exampleNet_preWeight_eq (t : Fin 3) (p : Fin 5) :
    exampleNet.preWeight t p =
      match t.val, p.val with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 2 => 1
      | 2, 2 => 1
      | _, _ => 0 := by
  rw [QPNNet.preWeight_eq_sum]
  fin_cases t <;> fin_cases p <;> simp [exampleNet, exampleArcs]

private theorem exampleNet_postWeight_eq (t : Fin 3) (p : Fin 5) :
    exampleNet.postWeight t p =
      match t.val, p.val with
      | 0, 2 => 2
      | 1, 3 => 1
      | 2, 4 => 1
      | _, _ => 0 := by
  rw [QPNNet.postWeight_eq_sum]
  fin_cases t <;> fin_cases p <;> simp [exampleNet, exampleArcs]

/-- The Section IV QPN is conservative: every transition consumes and produces the exact same
total number of tokens ($T_1$: $2 = 2$; $T_2$: $1 = 1$; $T_3$: $1 = 1$). -/
theorem exampleNet_isConservative : exampleNet.IsConservative := by
  rw [QPNNet.isConservative_iff]
  intro t
  simp_rw [exampleNet_preWeight_eq, exampleNet_postWeight_eq]
  fin_cases t <;> decide

/-- Full 6-tuple `QuantumPetriNet` witness built on `exampleNet` with $n = 3$ 2-qubit $q$-tokens
initialized to $\mu_0(P_1) = \{d_1, d_2\}$, $\mu_0(P_2) = \{d_3\}$ (Definition 1 non-vacuity). -/
noncomputable def exampleQuantumPetriNet : QuantumPetriNet (Fin 3) (Fin 5) (Fin 3) 2 where
  nonemptyToken := ⟨0⟩
  net := exampleNet
  marking _ :=
    fun p ↦ match p with
      | ⟨0, _⟩ => {0, 1}
      | ⟨1, _⟩ => {2}
      | _ => ∅
  marking_partition _ := by
    rw [isPartitionMarking_iff]
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    · decide
  qubits _ :=
    { state := fun _ _ _ ↦ ket ![false, false]
      norm_state := fun _ _ _ ↦ norm_ket _ }

/-- `exampleQuantumPetriNet.initCardMarking` equals `exampleInitMarking = (2, 1, 0, 0, 0)`. -/
theorem exampleQuantumPetriNet_initCardMarking :
    exampleQuantumPetriNet.initCardMarking = exampleInitMarking := by
  funext p
  rw [QuantumPetriNet.initCardMarking_apply]
  fin_cases p <;> decide

/-- Explicit computational step function for `exampleNet` matching `stepMarking`. -/
private def exampleStep (a : Fin 4) (μ : Fin 5 → ℕ) : Fin 5 → ℕ :=
  match a with
  | ⟨1, _⟩ => if 1 ≤ μ 0 ∧ 1 ≤ μ 1 then ![μ 0 - 1, μ 1 - 1, μ 2 + 2, μ 3, μ 4] else μ
  | ⟨2, _⟩ => if 1 ≤ μ 2 then ![μ 0, μ 1, μ 2 - 1, μ 3 + 1, μ 4] else μ
  | ⟨3, _⟩ => if 1 ≤ μ 2 then ![μ 0, μ 1, μ 2 - 1, μ 3, μ 4 + 1] else μ
  | _ => μ

private theorem exampleNet_isEnabled_zero (μ : Fin 5 → ℕ) :
    exampleNet.IsEnabled 0 μ ↔ 1 ≤ μ 0 ∧ 1 ≤ μ 1 := by
  rw [QPNNet.isEnabled_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    rw [exampleNet_preWeight_eq] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ p
    rw [exampleNet_preWeight_eq]
    fin_cases p <;> simp [h0, h1]

private theorem exampleNet_isEnabled_one (μ : Fin 5 → ℕ) :
    exampleNet.IsEnabled 1 μ ↔ 1 ≤ μ 2 := by
  rw [QPNNet.isEnabled_iff]
  constructor
  · intro h
    have h2 := h 2
    rw [exampleNet_preWeight_eq] at h2
    exact h2
  · intro h2 p
    rw [exampleNet_preWeight_eq]
    fin_cases p <;> simp [h2]

private theorem exampleNet_isEnabled_two (μ : Fin 5 → ℕ) :
    exampleNet.IsEnabled 2 μ ↔ 1 ≤ μ 2 := by
  rw [QPNNet.isEnabled_iff]
  constructor
  · intro h
    have h2 := h 2
    rw [exampleNet_preWeight_eq] at h2
    exact h2
  · intro h2 p
    rw [exampleNet_preWeight_eq]
    fin_cases p <;> simp [h2]

private theorem exampleNet_fire_zero (μ : Fin 5 → ℕ) :
    exampleNet.fire 0 μ = ![μ 0 - 1, μ 1 - 1, μ 2 + 2, μ 3, μ 4] := by
  funext p
  rw [QPNNet.fire_apply, exampleNet_preWeight_eq, exampleNet_postWeight_eq]
  fin_cases p <;> rfl

private theorem exampleNet_fire_one (μ : Fin 5 → ℕ) :
    exampleNet.fire 1 μ = ![μ 0, μ 1, μ 2 - 1, μ 3 + 1, μ 4] := by
  funext p
  rw [QPNNet.fire_apply, exampleNet_preWeight_eq, exampleNet_postWeight_eq]
  fin_cases p <;> rfl

private theorem exampleNet_fire_two (μ : Fin 5 → ℕ) :
    exampleNet.fire 2 μ = ![μ 0, μ 1, μ 2 - 1, μ 3, μ 4 + 1] := by
  funext p
  rw [QPNNet.fire_apply, exampleNet_preWeight_eq, exampleNet_postWeight_eq]
  fin_cases p <;> rfl

/-- Transition width of `exampleNet` is $\lceil\log_2(3+1)\rceil = 2$, so $K = 2^2 = 4$. -/
theorem exampleNet_transWidth : transWidth (Fintype.card (Fin 3)) = 2 := by
  rw [transWidth_eq]
  decide

/-- Marking place width for $n = 3$ tokens is $\lceil\log_2(3+1)\rceil = 2$. -/
theorem exampleNet_placeWidth : placeWidth 3 = 2 := by
  rw [placeWidth_eq]
  decide

/-- Total Phase-I qubits for Section IV ($m = 5, n = 3, k = 3, p = 3$) equals `19` (10 marking
qubits + 6 transition qubits + 3 firing qubits, matching Appendix A Listing 3 `main.tex:1294-1302`).
-/
theorem exampleNet_totalQubits : totalQubits 5 3 3 3 = 19 := by
  rw [totalQubits_eq, placeWidth_eq, transWidth_eq]
  decide

/-- Maximum markings bound $L = \binom{3 + 5 - 1}{5 - 1} = \binom{7}{4} = 35$. -/
theorem exampleNet_maxMarkings : maxMarkings 3 5 = 35 := by
  rw [maxMarkings_eq]
  decide

/-- Canonical equivalence `Fin 3 ≃ Fin (Fintype.card (Fin 3))`. -/
def exampleTransEquiv : Fin 3 ≃ Fin (Fintype.card (Fin 3)) :=
  Equiv.refl (Fin 3)

private theorem exampleNet_four_eq : 4 = 2 ^ transWidth (Fintype.card (Fin 3)) := by
  rw [exampleNet_transWidth]
  norm_num

private theorem exampleNet_decodeTrans (a : Fin 4) :
    decodeTrans exampleTransEquiv (finCongr exampleNet_four_eq a) =
      match a with
      | ⟨0, _⟩ => none
      | ⟨1, _⟩ => some 0
      | ⟨2, _⟩ => some 1
      | ⟨3, _⟩ => some 2 := by
  rw [decodeTrans_eq]
  fin_cases a <;> decide

private theorem exampleNet_stepMarking_eq (a : Fin 4) (μ : Fin 5 → ℕ) :
    stepMarking exampleNet exampleTransEquiv (finCongr exampleNet_four_eq a) μ =
      exampleStep a μ := by
  have hdec := exampleNet_decodeTrans a
  fin_cases a
  · rw [stepMarking_of_decodeTrans_none exampleNet exampleTransEquiv hdec]
    rfl
  · by_cases hen : exampleNet.IsEnabled 0 μ
    · rw [stepMarking_of_decodeTrans_some_enabled exampleNet exampleTransEquiv hdec hen,
        exampleNet_fire_zero]
      have h12 := (exampleNet_isEnabled_zero μ).mp hen
      change _ = if 1 ≤ μ 0 ∧ 1 ≤ μ 1 then ![μ 0 - 1, μ 1 - 1, μ 2 + 2, μ 3, μ 4] else μ
      simp [h12]
    · rw [stepMarking_of_decodeTrans_some_not_enabled exampleNet exampleTransEquiv hdec hen]
      have h12 : ¬ (1 ≤ μ 0 ∧ 1 ≤ μ 1) := mt (exampleNet_isEnabled_zero μ).mpr hen
      change _ = if 1 ≤ μ 0 ∧ 1 ≤ μ 1 then ![μ 0 - 1, μ 1 - 1, μ 2 + 2, μ 3, μ 4] else μ
      simp [h12]
  · by_cases hen : exampleNet.IsEnabled 1 μ
    · rw [stepMarking_of_decodeTrans_some_enabled exampleNet exampleTransEquiv hdec hen,
        exampleNet_fire_one]
      have h2 := (exampleNet_isEnabled_one μ).mp hen
      change _ = if 1 ≤ μ 2 then ![μ 0, μ 1, μ 2 - 1, μ 3 + 1, μ 4] else μ
      simp [h2]
    · rw [stepMarking_of_decodeTrans_some_not_enabled exampleNet exampleTransEquiv hdec hen]
      have h2 : ¬ 1 ≤ μ 2 := mt (exampleNet_isEnabled_one μ).mpr hen
      change _ = if 1 ≤ μ 2 then ![μ 0, μ 1, μ 2 - 1, μ 3 + 1, μ 4] else μ
      simp [h2]
  · by_cases hen : exampleNet.IsEnabled 2 μ
    · rw [stepMarking_of_decodeTrans_some_enabled exampleNet exampleTransEquiv hdec hen,
        exampleNet_fire_two]
      have h2 := (exampleNet_isEnabled_two μ).mp hen
      change _ = if 1 ≤ μ 2 then ![μ 0, μ 1, μ 2 - 1, μ 3, μ 4 + 1] else μ
      simp [h2]
    · rw [stepMarking_of_decodeTrans_some_not_enabled exampleNet exampleTransEquiv hdec hen]
      have h2 : ¬ 1 ≤ μ 2 := mt (exampleNet_isEnabled_two μ).mpr hen
      change _ = if 1 ≤ μ 2 then ![μ 0, μ 1, μ 2 - 1, μ 3, μ 4 + 1] else μ
      simp [h2]

private def exampleTrace3 (t : Fin 4 × Fin 4 × Fin 4) : Fin 5 → ℕ :=
  exampleStep t.2.2 (exampleStep t.2.1 (exampleStep t.1 exampleInitMarking))

private theorem traceMarking_three_eq
    (α : Fin 3 → Fin (2 ^ transWidth (Fintype.card (Fin 3)))) :
    traceMarking exampleNet exampleTransEquiv exampleInitMarking α =
      stepMarking exampleNet exampleTransEquiv (α 2)
        (stepMarking exampleNet exampleTransEquiv (α 1)
          (stepMarking exampleNet exampleTransEquiv (α 0) exampleInitMarking)) := by
  rw [traceMarking_eq_steps, traceMarkingSteps_succ, traceMarkingSteps_succ,
    traceMarkingSteps_succ, traceMarkingSteps_zero]
  rfl

private theorem solutionCount_exampleNet_eq (μ_d : Fin 5 → ℕ) :
    solutionCount exampleNet exampleTransEquiv 3 exampleInitMarking μ_d =
      (Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 ↦ exampleTrace3 t = μ_d).card := by
  rw [solutionCount_eq]
  let e4 : Fin 4 ≃ Fin (2 ^ transWidth (Fintype.card (Fin 3))) := finCongr exampleNet_four_eq
  let eTrip : (Fin 4 × Fin 4 × Fin 4) ≃
      (Fin 3 → Fin (2 ^ transWidth (Fintype.card (Fin 3)))) :=
    { toFun := fun t i ↦ match i with
        | ⟨0, _⟩ => e4 t.1
        | ⟨1, _⟩ => e4 t.2.1
        | ⟨2, _⟩ => e4 t.2.2
      invFun := fun α ↦ (e4.symm (α 0), e4.symm (α 1), e4.symm (α 2))
      left_inv := fun ⟨a, b, c⟩ ↦ by simp
      right_inv := fun α ↦ by
        funext i
        fin_cases i <;> simp }
  refine Finset.card_bij (fun α _ ↦ eTrip.symm α) ?_ ?_ ?_
  · intro α hα
    have htr : traceMarking exampleNet exampleTransEquiv exampleInitMarking α = μ_d :=
      (Finset.mem_filter.mp hα).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hstep : traceMarking exampleNet exampleTransEquiv exampleInitMarking α =
        exampleTrace3 (eTrip.symm α) := by
      rw [traceMarking_three_eq]
      have ha0 : α 0 = e4 (e4.symm (α 0)) := (e4.apply_symm_apply _).symm
      have ha1 : α 1 = e4 (e4.symm (α 1)) := (e4.apply_symm_apply _).symm
      have ha2 : α 2 = e4 (e4.symm (α 2)) := (e4.apply_symm_apply _).symm
      rw [ha0, ha1, ha2]
      simp only [exampleTrace3, eTrip, Equiv.coe_fn_symm_mk]
      rw [exampleNet_stepMarking_eq, exampleNet_stepMarking_eq, exampleNet_stepMarking_eq]
    exact hstep.symm.trans htr
  · intro α₁ _ α₂ _ heq
    exact eTrip.symm.injective heq
  · intro t ht
    have htr : exampleTrace3 t = μ_d := (Finset.mem_filter.mp ht).2
    refine ⟨eTrip t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eTrip.symm_apply_apply t⟩
    rw [traceMarking_three_eq]
    simp only [eTrip, Equiv.coe_fn_mk]
    rw [exampleNet_stepMarking_eq, exampleNet_stepMarking_eq, exampleNet_stepMarking_eq]
    exact htr

/-- **Section IV Table 4 Verification (`main.tex:620-784`)**: after $p = 3$ iterations of Phase I on
`exampleNet`, the 64 computational branches partition across the 7 reachable markings with exact
multiplicities `27, 19, 7, 7, 1, 2, 1`. -/
theorem exampleNet_table4_counts :
    solutionCount exampleNet exampleTransEquiv 3 exampleInitMarking ![2, 1, 0, 0, 0] = 27 ∧
    solutionCount exampleNet exampleTransEquiv 3 exampleInitMarking ![1, 0, 2, 0, 0] = 19 ∧
    solutionCount exampleNet exampleTransEquiv 3 exampleInitMarking ![1, 0, 1, 1, 0] = 7 ∧
    solutionCount exampleNet exampleTransEquiv 3 exampleInitMarking ![1, 0, 1, 0, 1] = 7 ∧
    solutionCount exampleNet exampleTransEquiv 3 exampleInitMarking ![1, 0, 0, 2, 0] = 1 ∧
    solutionCount exampleNet exampleTransEquiv 3 exampleInitMarking ![1, 0, 0, 1, 1] = 2 ∧
    solutionCount exampleNet exampleTransEquiv 3 exampleInitMarking ![1, 0, 0, 0, 2] = 1 := by
  simp only [solutionCount_exampleNet_eq]
  decide

/-- **Section IV Figure 3 Verification (`main.tex:795-835`)**: all 6 non-initial target markings
tested in Figure 3 are reachable from `(2, 1, 0, 0, 0)` within $p = 3$ iterations. -/
theorem exampleNet_reachable_targets :
    exampleNet.ReachableWithin 3 exampleInitMarking ![1, 0, 2, 0, 0] ∧
    exampleNet.ReachableWithin 3 exampleInitMarking ![1, 0, 1, 1, 0] ∧
    exampleNet.ReachableWithin 3 exampleInitMarking ![1, 0, 1, 0, 1] ∧
    exampleNet.ReachableWithin 3 exampleInitMarking ![1, 0, 0, 2, 0] ∧
    exampleNet.ReachableWithin 3 exampleInitMarking ![1, 0, 0, 1, 1] ∧
    exampleNet.ReachableWithin 3 exampleInitMarking ![1, 0, 0, 0, 2] := by
  have ⟨_, h1, h2, h3, h4, h5, h6⟩ := exampleNet_table4_counts
  simp only [reachableWithin_iff_zero_lt_solutionCount exampleNet exampleTransEquiv]
  omega

/-- Reachability invariant of `exampleNet`: every marking reachable from `(2, 1, 0, 0, 0)` either
equals `(2, 1, 0, 0, 0)` or satisfies `μ 0 = 1 ∧ μ 1 = 0 ∧ μ 2 + μ 3 + μ 4 = 2`. -/
theorem exampleNet_reachable_invariant {μ : Fin 5 → ℕ}
    (h : exampleNet.Reachable exampleInitMarking μ) :
    μ = exampleInitMarking ∨ (μ 0 = 1 ∧ μ 1 = 0 ∧ μ 2 + μ 3 + μ 4 = 2) := by
  obtain ⟨σ, hseq⟩ := (exampleNet.reachable_iff _ _).mp h
  suffices ∀ {μ₁ μ₂ : Fin 5 → ℕ} {τ : List (Fin 3)},
      exampleNet.FiresSeq μ₁ τ μ₂ →
      (μ₁ = exampleInitMarking ∨ (μ₁ 0 = 1 ∧ μ₁ 1 = 0 ∧ μ₁ 2 + μ₁ 3 + μ₁ 4 = 2)) →
      (μ₂ = exampleInitMarking ∨ (μ₂ 0 = 1 ∧ μ₂ 1 = 0 ∧ μ₂ 2 + μ₂ 3 + μ₂ 4 = 2)) from
    this hseq (Or.inl rfl)
  intro μ₁ μ₂ τ hseq
  induction hseq with
  | nil _ => exact id
  | @cons t _ μ _ _ hstep _ ih =>
    intro hinv
    apply ih
    obtain ⟨hen, heq⟩ := (exampleNet.firesStep_iff _ _ _).mp hstep
    subst heq
    have htc : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
    rcases htc with rfl | rfl | rfl
    · rw [exampleNet_isEnabled_zero] at hen
      rw [exampleNet_fire_zero]
      rcases hinv with rfl | ⟨_, h1, _⟩
      · right
        decide
      · omega
    · rw [exampleNet_isEnabled_one] at hen
      rw [exampleNet_fire_one]
      rcases hinv with rfl | ⟨h0, h1, hsum⟩
      · simp [exampleInitMarking] at hen
      · right
        refine ⟨h0, h1, ?_⟩
        change (μ 2 - 1) + (μ 3 + 1) + μ 4 = 2
        omega
    · rw [exampleNet_isEnabled_two] at hen
      rw [exampleNet_fire_two]
      rcases hinv with rfl | ⟨h0, h1, hsum⟩
      · simp [exampleInitMarking] at hen
      · right
        refine ⟨h0, h1, ?_⟩
        change (μ 2 - 1) + μ 3 + (μ 4 + 1) = 2
        omega

private theorem exampleNet_not_reachable_of_invariant_fail (μ : Fin 5 → ℕ)
    (h0 : μ ≠ exampleInitMarking)
    (h1 : ¬ (μ 0 = 1 ∧ μ 1 = 0 ∧ μ 2 + μ 3 + μ 4 = 2)) :
    ¬ exampleNet.Reachable exampleInitMarking μ := by
  intro hr
  rcases exampleNet_reachable_invariant hr with heq | hinv
  · exact h0 heq
  · exact h1 hinv

/-- **Section IV Figure 4 Verification (`main.tex:844, 856-896`)**: all 6 non-reachable target
markings tested in Figure 4, as well as the 4-token vector `(2, 1, 1, 0, 0)` mentioned in the
text (`main.tex:844`), are genuinely unreachable from `(2, 1, 0, 0, 0)` in any number of steps. -/
theorem exampleNet_unreachable_targets :
    ¬ exampleNet.Reachable exampleInitMarking ![1, 1, 1, 0, 0] ∧
    ¬ exampleNet.Reachable exampleInitMarking ![0, 1, 2, 0, 0] ∧
    ¬ exampleNet.Reachable exampleInitMarking ![0, 1, 0, 2, 0] ∧
    ¬ exampleNet.Reachable exampleInitMarking ![0, 0, 3, 0, 0] ∧
    ¬ exampleNet.Reachable exampleInitMarking ![0, 0, 0, 3, 0] ∧
    ¬ exampleNet.Reachable exampleInitMarking ![0, 0, 0, 0, 3] ∧
    ¬ exampleNet.Reachable exampleInitMarking ![2, 1, 1, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact exampleNet_not_reachable_of_invariant_fail _ (by decide) (by decide)

/-- **Concrete Counterexample to Footnote 4 (`main.tex:192-196`) on the Section IV QPN**:
transition $T_1$ (`0`) is enabled at `(2, 1, 0, 0, 0)` and disabled at `fire 0 (2, 1, 0, 0, 0) =
(1, 0, 2, 0, 0)`, so Footnote 4's literal matrix $U_{T_1}^{\mathrm{lit}}$ is **not unitary**. -/
theorem exampleNet_literalTransition_not_unitary :
    literalSingleTransMatrix exampleNet 0 3 ∉
      Matrix.unitaryGroup (MarkingReg (Fin 5) 3 × Bool) ℂ := by
  have hen : exampleNet.IsEnabled 0 exampleInitMarking :=
    (exampleNet_isEnabled_zero exampleInitMarking).mpr (by decide)
  have hdis : ¬ exampleNet.IsEnabled 0 (exampleNet.fire 0 exampleInitMarking) := by
    rw [exampleNet_fire_zero, exampleNet_isEnabled_zero]
    decide
  exact literalSingleTransMatrix_not_mem_unitaryGroup exampleNet exampleNet_isConservative 0
    (le_of_eq exampleInitMarking_sum) exampleInitMarking_le hen hdis

/-- Bound proof for the reachable Section IV target `(1, 0, 2, 0, 0)`. -/
theorem exampleTargetReach_le : ∀ p : Fin 5, (![1, 0, 2, 0, 0] : Fin 5 → ℕ) p ≤ 3 := by
  intro p
  fin_cases p <;> decide

/-- Bound proof for the unreachable Section IV target `(1, 1, 1, 0, 0)`. -/
theorem exampleTargetUnreach_le : ∀ p : Fin 5, (![1, 1, 1, 0, 0] : Fin 5 → ℕ) p ≤ 3 := by
  intro p
  fin_cases p <;> decide

/-- **Joint Non-Vacuity Witness on Intended Domain (Section IV QPN)**: simultaneously witnesses
Lemma 1 (`transitionMatrix_mem_unitaryGroup`), exact Phase-I support (`64`), Theorem 1 reachable
amplification on `(1, 0, 2, 0, 0)` (`≥ 45/64`), and Theorem 1 zero false-positive soundness on
`(1, 1, 1, 0, 0)`. -/
theorem exampleNet_algorithm1_witness :
    transitionMatrix exampleNet exampleTransEquiv 3 ∈
        Matrix.unitaryGroup (StepBasis (Fin 5) (Fin 3) 3) ℂ ∧
      (Finset.univ.filter fun x : AlgoBasis (Fin 5) (Fin 3) 3 3 ↦
        (phaseIState exampleNet exampleTransEquiv 3 3
          (encodeMarking 3 exampleInitMarking exampleInitMarking_le)).ofLp x ≠ 0).card = 64 ∧
      (45 / 64 : ℝ) ≤
        algoSingleShotProb exampleNet exampleTransEquiv 3
          exampleInitMarking_le exampleTargetReach_le ∧
      markingMeasureProb
        (groverState exampleNet exampleTransEquiv 3 3
          (encodeMarking 3 exampleInitMarking exampleInitMarking_le)
          (encodeMarking 3 ![1, 1, 1, 0, 0] exampleTargetUnreach_le) 1)
        (encodeMarking 3 ![1, 1, 1, 0, 0] exampleTargetUnreach_le) = 0 := by
  have hU := transitionMatrix_mem_unitaryGroup exampleNet exampleTransEquiv 3
  have hsupp :
      (Finset.univ.filter fun x : AlgoBasis (Fin 5) (Fin 3) 3 3 ↦
        (phaseIState exampleNet exampleTransEquiv 3 3
          (encodeMarking 3 exampleInitMarking exampleInitMarking_le)).ofLp x ≠ 0).card = 64 := by
    rw [card_phaseI_support exampleNet exampleNet_isConservative exampleTransEquiv
      (le_of_eq exampleInitMarking_sum) exampleInitMarking_le, exampleNet_transWidth]
    norm_num
  have hreach : exampleNet.ReachableWithin 3 exampleInitMarking ![1, 0, 2, 0, 0] :=
    exampleNet_reachable_targets.1
  have hsol19 : solutionCount exampleNet exampleTransEquiv 3 exampleInitMarking ![1, 0, 2, 0, 0] =
      19 := exampleNet_table4_counts.2.1
  have hprob_ge : (45 / 64 : ℝ) ≤
      algoSingleShotProb exampleNet exampleTransEquiv 3
        exampleInitMarking_le exampleTargetReach_le := by
    have ⟨hmax, _, _⟩ := algorithm1_reachable_prob_ge exampleNet exampleNet_isConservative
      exampleTransEquiv (le_of_eq exampleInitMarking_sum)
      exampleInitMarking_le exampleTargetReach_le hreach
    rw [hsol19, exampleNet_transWidth] at hmax
    have h45 : (45 / 64 : ℝ) ≤ max ((19 : ℝ) / ((2 ^ 2 : ℝ) ^ 3))
        (1 - (19 : ℝ) / ((2 ^ 2 : ℝ) ^ 3)) := by
      refine le_trans ?_ (le_max_right _ _)
      norm_num
    exact le_trans h45 hmax
  have hunreach : ¬ exampleNet.ReachableWithin 3 exampleInitMarking ![1, 1, 1, 0, 0] := fun hr ↦
    exampleNet_unreachable_targets.1 hr.reachable
  have hzero := algorithm1_unreachable_prob_zero exampleNet exampleNet_isConservative
    exampleTransEquiv (le_of_eq exampleInitMarking_sum) exampleInitMarking_le
    exampleTargetUnreach_le hunreach 1
  exact ⟨hU, hsupp, hprob_ge, hzero⟩

end SectionIVExample

section ComplexityAnalysis

/-- For any integer $x \ge 1$, $\lceil \log_2 x \rceil \le \log_2 x + 1$. -/
theorem clog_two_le_logb_add_one {x : ℕ} (hx : 1 ≤ x) :
    (Nat.clog 2 x : ℝ) ≤ Real.logb 2 (x : ℝ) + 1 := by
  by_cases hx1 : x = 1
  · subst hx1
    simp [Nat.clog_one_right]
  · have hlt1 : 1 < x := by omega
    have hpow : 2 ^ (Nat.clog 2 x - 1) < x := Nat.pow_pred_clog_lt_self 2 hlt1
    have hpow_r : (2 : ℝ) ^ (Nat.clog 2 x - 1) < (x : ℝ) := by exact_mod_cast hpow
    have hlog : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 x - 1)) < Real.logb 2 (x : ℝ) :=
      Real.logb_lt_logb (by norm_num) (by positivity) hpow_r
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hpos : 1 ≤ Nat.clog 2 x := Nat.clog_pos (by norm_num) hlt1
    have hcast : ((Nat.clog 2 x - 1 : ℕ) : ℝ) = (Nat.clog 2 x : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hpos
    linarith

/-- **Section V Space Complexity (`main.tex:909-919`)**: the total Phase-I qubit count
`totalQubits m n k p = m * ⌈log₂(n+1)⌉ + p * ⌈log₂(k+1)⌉ + p` is explicitly bounded by
$m (\log_2(n + 1) + 1) + p (\log_2(k + 1) + 2) = O(m \log n + p \log k + p)$. -/
theorem totalQubits_le_log_bound (m n k p : ℕ) :
    (totalQubits m n k p : ℝ) ≤
      (m : ℝ) * (Real.logb 2 (n + 1 : ℝ) + 1) +
        (p : ℝ) * (Real.logb 2 (k + 1 : ℝ) + 1) + (p : ℝ) := by
  rw [totalQubits_eq, placeWidth_eq, transWidth_eq]
  have hn : (Nat.clog 2 (n + 1) : ℝ) ≤ Real.logb 2 (n + 1 : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using clog_two_le_logb_add_one (x := n + 1) (by omega)
  have hk : (Nat.clog 2 (k + 1) : ℝ) ≤ Real.logb 2 (k + 1 : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using clog_two_le_logb_add_one (x := k + 1) (by omega)
  push_cast
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  nlinarith

/-- Worst-case Phase-I gate cost model $C_A = p \cdot k \cdot m \cdot \lceil \log_2(n + 1) \rceil$
(`main.tex:923`). -/
def phaseIGateCost (m n k p : ℕ) : ℕ :=
  p * k * m * placeWidth n

/-- Oracle and zero-reflection gate cost model $C_O = C_{S_0} = m \cdot \lceil \log_2(n + 1) \rceil$
(`main.tex:934`). -/
def oracleGateCost (m n : ℕ) : ℕ :=
  m * placeWidth n

/-- Phase-II gate cost for `r` Grover iterations: $r (C_O + 2 C_A + C_{S_0})$ (`main.tex:930-934`).
-/
def phaseIIGateCost (m n k p r : ℕ) : ℕ :=
  r * (oracleGateCost m n + 2 * phaseIGateCost m n k p + oracleGateCost m n)

/-- Total gate cost of Algorithm 1 (Phase I plus `r` iterations of Phase II, `main.tex:945-953`).
-/
def totalGateCost (m n k p r : ℕ) : ℕ :=
  phaseIGateCost m n k p + phaseIIGateCost m n k p r

/-- **Section V Time Complexity — Sharp True Bound (`main.tex:923-954`)**: for any QPN with
$m = |P|, k = |T|$, $p \ge 1$ iterations, and reachable target $\mu_d$, the total gate cost at
optimal Grover iteration count $r^* = \mathrm{algoOptimalIterations}$ is bounded by
$(\pi \sqrt{N_{\mathrm{Phase\,I}} / M_{\mathrm{sol}}} + 1) \cdot p k m (\log_2(n + 1) + 1)$,
where $N_{\mathrm{Phase\,I}} = (2^{\lceil\log_2(k+1)\rceil})^p$ is the actual Phase-I computational
search-space size. -/
theorem algorithm1_totalGateCost_bound {P : Type*} {T : Type*}
    [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]
    (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T))
    (n : ℕ) {p : ℕ} (hp : 1 ≤ p) {μ₀ μ_d : P → ℕ}
    (hreach : N.ReachableWithin p μ₀ μ_d) :
    (totalGateCost (Fintype.card P) n (Fintype.card T) p
        (algoOptimalIterations N eT p μ₀ μ_d) : ℝ) ≤
      (Real.pi * Real.sqrt ((((2 ^ transWidth (Fintype.card T)) ^ p : ℕ) : ℝ) /
          (solutionCount N eT p μ₀ μ_d : ℝ)) + 1) *
        ((p : ℝ) * (Fintype.card T : ℝ) * (Fintype.card P : ℝ) *
          (Real.logb 2 (n + 1 : ℝ) + 1)) := by
  have : Nonempty T := N.nonemptyTrans
  have hk : 1 ≤ Fintype.card T := Fintype.card_pos
  have hiter := algoOptimalIterations_le N eT hreach
  have horacle_le :
      oracleGateCost (Fintype.card P) n ≤ phaseIGateCost (Fintype.card P) n (Fintype.card T) p := by
    unfold oracleGateCost phaseIGateCost
    have hpk : 1 ≤ p * Fintype.card T := Nat.mul_pos hp hk
    calc
      Fintype.card P * placeWidth n = 1 * (Fintype.card P * placeWidth n) := (one_mul _).symm
      _ ≤ (p * Fintype.card T) * (Fintype.card P * placeWidth n) := Nat.mul_le_mul_right _ hpk
      _ = p * Fintype.card T * Fintype.card P * placeWidth n := by ring
  have htot_nat :
      totalGateCost (Fintype.card P) n (Fintype.card T) p
          (algoOptimalIterations N eT p μ₀ μ_d) ≤
        (4 * algoOptimalIterations N eT p μ₀ μ_d + 1) *
          phaseIGateCost (Fintype.card P) n (Fintype.card T) p := by
    unfold totalGateCost phaseIIGateCost
    have hstep :
        oracleGateCost (Fintype.card P) n +
          2 * phaseIGateCost (Fintype.card P) n (Fintype.card T) p +
          oracleGateCost (Fintype.card P) n ≤
        4 * phaseIGateCost (Fintype.card P) n (Fintype.card T) p := by omega
    calc
      phaseIGateCost (Fintype.card P) n (Fintype.card T) p +
          algoOptimalIterations N eT p μ₀ μ_d *
            (oracleGateCost (Fintype.card P) n +
              2 * phaseIGateCost (Fintype.card P) n (Fintype.card T) p +
              oracleGateCost (Fintype.card P) n)
        ≤ phaseIGateCost (Fintype.card P) n (Fintype.card T) p +
            algoOptimalIterations N eT p μ₀ μ_d *
              (4 * phaseIGateCost (Fintype.card P) n (Fintype.card T) p) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hstep) _
      _ = (4 * algoOptimalIterations N eT p μ₀ μ_d + 1) *
            phaseIGateCost (Fintype.card P) n (Fintype.card T) p := by ring
  have htot_r :
      (totalGateCost (Fintype.card P) n (Fintype.card T) p
          (algoOptimalIterations N eT p μ₀ μ_d) : ℝ) ≤
        (4 * (algoOptimalIterations N eT p μ₀ μ_d : ℝ) + 1) *
          ((p : ℝ) * (Fintype.card T : ℝ) * (Fintype.card P : ℝ) * (placeWidth n : ℝ)) := by
    have h1 :
        (totalGateCost (Fintype.card P) n (Fintype.card T) p
            (algoOptimalIterations N eT p μ₀ μ_d) : ℝ) ≤
          ((4 * algoOptimalIterations N eT p μ₀ μ_d + 1) *
            phaseIGateCost (Fintype.card P) n (Fintype.card T) p : ℕ) :=
      Nat.cast_le.mpr htot_nat
    simpa [phaseIGateCost, Nat.cast_mul, Nat.cast_add] using h1
  have hn : (placeWidth n : ℝ) ≤ Real.logb 2 (n + 1 : ℝ) + 1 := by
    rw [placeWidth_eq]
    simpa [Nat.cast_add, Nat.cast_one] using clog_two_le_logb_add_one (x := n + 1) (by omega)
  have h4r : 4 * (algoOptimalIterations N eT p μ₀ μ_d : ℝ) + 1 ≤
      Real.pi * Real.sqrt ((((2 ^ transWidth (Fintype.card T)) ^ p : ℕ) : ℝ) /
        (solutionCount N eT p μ₀ μ_d : ℝ)) + 1 := by
    linarith
  have hbase_nn : (0 : ℝ) ≤
      (p : ℝ) * (Fintype.card T : ℝ) * (Fintype.card P : ℝ) * (placeWidth n : ℝ) := by positivity
  have hbase_le :
      (p : ℝ) * (Fintype.card T : ℝ) * (Fintype.card P : ℝ) * (placeWidth n : ℝ) ≤
        (p : ℝ) * (Fintype.card T : ℝ) * (Fintype.card P : ℝ) *
          (Real.logb 2 (n + 1 : ℝ) + 1) := by
    have h0 : (0 : ℝ) ≤ (p : ℝ) * (Fintype.card T : ℝ) * (Fintype.card P : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hn h0
  calc
    (totalGateCost (Fintype.card P) n (Fintype.card T) p
        (algoOptimalIterations N eT p μ₀ μ_d) : ℝ)
      ≤ (4 * (algoOptimalIterations N eT p μ₀ μ_d : ℝ) + 1) *
          ((p : ℝ) * (Fintype.card T : ℝ) * (Fintype.card P : ℝ) * (placeWidth n : ℝ)) := htot_r
    _ ≤ (Real.pi * Real.sqrt ((((2 ^ transWidth (Fintype.card T)) ^ p : ℕ) : ℝ) /
          (solutionCount N eT p μ₀ μ_d : ℝ)) + 1) *
        ((p : ℝ) * (Fintype.card T : ℝ) * (Fintype.card P : ℝ) * (placeWidth n : ℝ)) :=
      mul_le_mul_of_nonneg_right h4r hbase_nn
    _ ≤ (Real.pi * Real.sqrt ((((2 ^ transWidth (Fintype.card T)) ^ p : ℕ) : ℝ) /
          (solutionCount N eT p μ₀ μ_d : ℝ)) + 1) *
        ((p : ℝ) * (Fintype.card T : ℝ) * (Fintype.card P : ℝ) *
          (Real.logb 2 (n + 1 : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hbase_le (by positivity)

/-- **Concrete Refutation of Section V's Claim $N \le \binom{n + m - 1}{m - 1}$ (`main.tex:926`)**:
on the paper's own Section IV QPN ($m = 5, n = 3, k = 3, p = 3$), the actual Phase-I computational
search-space size is `64`, which strictly exceeds $L = \binom{7}{4} = 35$. -/
theorem exampleNet_phaseI_support_gt_maxMarkings :
    maxMarkings 3 5 <
      (Finset.univ.filter fun x : AlgoBasis (Fin 5) (Fin 3) 3 3 ↦
        (phaseIState exampleNet exampleTransEquiv 3 3
          (encodeMarking 3 exampleInitMarking exampleInitMarking_le)).ofLp x ≠ 0).card := by
  rw [exampleNet_algorithm1_witness.2.1, exampleNet_maxMarkings]
  norm_num

/-- **General Refutation of Section V's Claim $N \le \binom{n + m - 1}{m - 1}$ at Depth Bound
$p = L$ (`main.tex:142, 926`)**: for **every** conservative QPN, setting $p = L = \binom{n + m - 1}
{m - 1}$ yields Phase-I computational search-space size $N_{\mathrm{Phase\,I}} = K^L \ge 2^L > L$,
strictly violating $N \le L$ (and growing exponentially in $L$). -/
theorem phaseI_support_gt_maxMarkings_at_depth_bound {P : Type*} {T : Type*}
    [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]
    (N : QPNNet P T) (hcons : N.IsConservative) (eT : T ≃ Fin (Fintype.card T))
    {n : ℕ} {μ₀ : P → ℕ} (hsum : ∑ q : P, μ₀ q ≤ n) (hμ₀ : ∀ q, μ₀ q ≤ n) :
    maxMarkings n (Fintype.card P) <
      (Finset.univ.filter fun x : AlgoBasis P T n (maxMarkings n (Fintype.card P)) ↦
        (phaseIState N eT n (maxMarkings n (Fintype.card P))
          (encodeMarking n μ₀ hμ₀)).ofLp x ≠ 0).card := by
  have : Nonempty T := N.nonemptyTrans
  rw [card_phaseI_support N hcons eT hsum hμ₀]
  have hK : 2 ≤ 2 ^ transWidth (Fintype.card T) := two_le_two_pow_transWidth Fintype.card_pos
  have hpow : 2 ^ maxMarkings n (Fintype.card P) ≤
      (2 ^ transWidth (Fintype.card T)) ^ maxMarkings n (Fintype.card P) :=
    Nat.pow_le_pow_left hK _
  exact lt_of_lt_of_le Nat.lt_two_pow_self hpow

end ComplexityAnalysis

end Papers.arxiv_2608_21428
