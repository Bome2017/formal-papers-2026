module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.HittingTimeHigh
public import Papers.arxiv_2608_18536.LightCone
public import Papers.arxiv_2608_18536.PauliKernel
public import Papers.arxiv_2608_18536.TwirlEnsembles

import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.Positivity

/-!
# Code-Distance Universality and Good Stabilizer Codes from Shallow Random-Matching Circuits

This module completes Section 2.3 and Section 1.2 of Emile Anand, Elia Gorokhovsky, Jennifer
Hritz, and Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford Circuits with Random
Matchings* (`arXiv:2608.18536v1`):

1. **Measurability and Union Bound (Eq. `(eq:code-prob)`, lines 524–539)**:
   for any two-qubit gate distribution $p_2$ satisfying `UniversalityConditions`,
   $$\Pr_{U \sim U_T}[\text{code distance} \ge d + 1]
     \ge 1 - \sum_{x : \mathrm{supp}_{\mathrm{log}}(x) \ne \emptyset} 3^{w_{\mathrm{log}}(x)}
       P^T(w(x), \le d).$$
2. **Theorem 2.3 / Theorem 1.2 (`randomMatchingCircuit_code_distance_universality`,
   `randomMatchingCircuit_good_stabilizer_code`, lines 150–155 and 554–591)**:
   depth $T = \lceil c \log n \rceil$ random-matching circuits achieve
   $$p_{\mathrm{code}} \ge 1 - n^{-m} - 2^{k - n(1 - H_2(d / n) - \log_2(3)(d / n) - \delta)}.$$
3. **Theorem 1.1 [Informal] (Rate–Distance Tradeoff, Section 1.2, lines 141–146)**:
   for $\rho \in (0, 3/4)$ with $1 - H_2(\rho) - \rho \log_2 3 > \varepsilon > 0$ and rate
   $0 \le R \le 1 - H_2(\rho) - \rho \log_2 3 - \varepsilon$, depth $T = O(\log n)$ circuits
   produce $[n, \lfloor R n \rfloor]$ stabilizer codes of distance at least
   $\lfloor \rho n \rfloor + 1$ with probability at least $1 - n^{-m} - 2^{-c' n}$
   (specialized in `TwirlCorollaries.lean` to Corollary 1.3 with explicit $O(n \log n)$ gate
   counts).

## Main declarations

* `Papers.arxiv_2608_18536.logicalSupportWeight`,
  `Papers.arxiv_2608_18536.IsNonzeroLogicalSupport`: logical weight $w(x_A)$ and nonzero logical
  support predicate $x_A \ne 0^k$.
* `Papers.arxiv_2608_18536.code_distance_prob_ge_one_sub_weightChainLeProb`:
  Equation `(eq:code-prob)` union bound and support-fiber collapse.
* `Papers.arxiv_2608_18536.randomMatchingCircuit_code_distance_universality`,
  `Papers.arxiv_2608_18536.randomMatchingCircuit_good_stabilizer_code`:
  Theorem 2.3 and Theorem 1.2.
* `Papers.arxiv_2608_18536.randomMatchingCircuit_asymptotic_good_code`:
  Section 1.2 Theorem 1.1 [Informal] rate–distance tradeoff theorem (lines 141–146).

## Source correspondence

* `arxiv_ver.tex`:
  - Section 1.2, Theorem 1.1 [Informal] (lines 141–146):
    `randomMatchingCircuit_asymptotic_good_code`.
  - Section 1.2, Theorem 1.2 (`\label{theorem: main}`, lines 150–155) and Section 2.3,
    Theorem 2.3 (`\label{thm:main-formal}`, lines 554–591):
    `randomMatchingCircuit_code_distance_universality`,
    `randomMatchingCircuit_good_stabilizer_code`.
  - Section 2.3 (lines 516–591): `code_distance_prob_ge_one_sub_weightChainLeProb` and proof of
    Theorem 2.3.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix Finset MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Measurability and Logical-Ancilla Support Fiber Counting -/

/-- Measurability of the Knill–Laflamme code-distance event
`{U | HasCodeDistanceAtLeast U k d}`. -/
lemma measurableSet_hasCodeDistanceAtLeast {n k d : ℕ} :
    MeasurableSet
      {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ | HasCodeDistanceAtLeast U k d} := by
  have hm (a b : Fin n → Fin 2) :
      Measurable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦ U a b := by
    change Measurable fun U : (Fin n → Fin 2) → (Fin n → Fin 2) → ℂ ↦ U a b
    exact (measurable_pi_apply b).comp (measurable_pi_apply a)
  have helem (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (x y : Fin k → Fin 2) :
      Measurable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦
        encodedMatrixElem U A x y := by
    simp only [encodedMatrixElem_def, encodedKet_apply]
    refine Finset.measurable_sum _ fun z₁ _ ↦ Finset.measurable_sum _ fun z₂ _ ↦ ?_
    exact ((continuous_star.measurable.comp (hm z₁ (logicalAncillaBasis x))).mul
      measurable_const).mul (hm z₂ (logicalAncillaBasis y))
  let x₀ : Fin k → Fin 2 := fun _ ↦ 0
  have heq : {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ | HasCodeDistanceAtLeast U k d} =
      ⋂ μ ∈ Finset.univ.filter (fun μ : Fin n → Fin 4 ↦
          1 ≤ pauliWeight μ ∧ pauliWeight μ ≤ d),
        ({U | (encodedMatrixElem U (pauliString μ) x₀ x₀).im = 0} ∩
          ⋂ x : Fin k → Fin 2, ⋂ y : Fin k → Fin 2,
            {U | encodedMatrixElem U (pauliString μ) x y =
              if x = y then encodedMatrixElem U (pauliString μ) x₀ x₀ else 0}) := by
    ext U
    simp only [Set.mem_ofPred_eq, hasCodeDistanceAtLeast_iff, Set.mem_iInter,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff]
    refine ⟨fun H μ hμ ↦ ?_, fun H μ h1 hd ↦ ?_⟩
    · rcases H μ hμ.1 hμ.2 with ⟨C, hC⟩
      refine ⟨?_, fun x y ↦ ?_⟩
      · have h0 := hC x₀ x₀
        simp only [↓reduceIte] at h0
        simp [h0]
      · have h0 := hC x₀ x₀
        simp only [↓reduceIte] at h0
        rw [hC x y, h0]
    · obtain ⟨him0, hxy⟩ := H μ ⟨h1, hd⟩
      refine ⟨(encodedMatrixElem U (pauliString μ) x₀ x₀).re, fun x y ↦ ?_⟩
      rw [hxy x y]
      have hre : ((encodedMatrixElem U (pauliString μ) x₀ x₀).re : ℂ) =
          encodedMatrixElem U (pauliString μ) x₀ x₀ := Complex.ext rfl him0.symm
      rw [hre]
  rw [heq]
  refine MeasurableSet.biInter (Finset.countable_toSet _) fun μ _ ↦ ?_
  have him_meas :
      MeasurableSet
        {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ |
          (encodedMatrixElem U (pauliString μ) x₀ x₀).im = 0} :=
    (measurableSet_singleton (0 : ℝ)).preimage
      (Complex.continuous_im.measurable.comp (helem (pauliString μ) x₀ x₀))
  refine him_meas.inter (MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun y ↦ ?_)
  refine measurableSet_eq_fun (helem (pauliString μ) x y) ?_
  split_ifs
  · exact helem (pauliString μ) x₀ x₀
  · exact measurable_const

/-- Hamming weight $w(x_A) = |\{i \in \mathrm{Fin}\,n : i < k \wedge x_i = 1\}|$ on the logical
coordinates $\{0, \dots, k - 1\}$. -/
def logicalSupportWeight {n : ℕ} (k : ℕ) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k ∧ x i = true).card

/-- Predicate $x_A \ne 0^k$ asserting that `x` has at least one active logical coordinate
$i < k$. -/
def IsNonzeroLogicalSupport {n : ℕ} (k : ℕ) (x : Fin n → Bool) : Prop :=
  ∃ i : Fin n, (i : ℕ) < k ∧ x i = true

instance instDecidableIsNonzeroLogicalSupport {n : ℕ} (k : ℕ) (x : Fin n → Bool) :
    Decidable (IsNonzeroLogicalSupport k x) := by
  unfold IsNonzeroLogicalSupport; infer_instance

/-- Identity $w(\mu) = w(b(\mu))$ relating `pauliWeight` to `bitStringWeight` of
`pauliBinarySupport`. -/
lemma pauliWeight_eq_bitStringWeight_pauliBinarySupport {n : ℕ} (μ : Fin n → Fin 4) :
    pauliWeight μ = bitStringWeight (pauliBinarySupport μ) := by
  rw [pauliWeight_def, bitStringWeight_def, filter_pauliBinarySupport_eq_pauliSupport]

/-- Every `x` has $w(x_A) \le w(x)$. -/
lemma logicalSupportWeight_le_bitStringWeight {n k : ℕ} (x : Fin n → Bool) :
    logicalSupportWeight k x ≤ bitStringWeight x := by
  refine Finset.card_le_card fun i hi ↦ ?_
  have h := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩

/-- Nonzero logical support implies positive total weight $1 \le w(x)$. -/
lemma one_le_bitStringWeight_of_isNonzeroLogicalSupport {n k : ℕ} {x : Fin n → Bool}
    (hx : IsNonzeroLogicalSupport k x) : 1 ≤ bitStringWeight x := by
  rcases hx with ⟨i, _, hxi⟩
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩⟩

/-- Binary support of a logical-ancilla Pauli string $\nu$ has nonzero logical support. -/
lemma isNonzeroLogicalSupport_pauliBinarySupport {n k : ℕ} {ν : Fin n → Fin 4}
    (hν : IsLogicalAncillaPauli (k := k) ν) :
    IsNonzeroLogicalSupport k (pauliBinarySupport ν) := by
  rcases hν.1 with ⟨i, hi, hνi⟩
  exact ⟨i, hi, by simp [pauliBinarySupport_apply, hνi]⟩

/-- Exact cardinality $3^{w(x_A)}$ of the fiber of logical-ancilla Pauli strings $\nu$ with binary
support $b(\nu) = x$ when $x_A \ne 0^k$ (Section 2.3, lines 536–539). -/
lemma card_filter_isLogicalAncillaPauli_pauliBinarySupport_eq {n k : ℕ}
    {x : Fin n → Bool} (hx : IsNonzeroLogicalSupport k x) :
    (Finset.univ.filter fun ν : Fin n → Fin 4 ↦
        IsLogicalAncillaPauli (k := k) ν ∧ pauliBinarySupport ν = x).card =
      3 ^ logicalSupportWeight k x := by
  classical
  let S := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k ∧ x i = true
  let g : (↥S → Fin 3) → (Fin n → Fin 4) := fun f i ↦
    if hS : i ∈ S then ⟨(f ⟨i, hS⟩).1 + 1, by omega⟩
    else if x i = true then 3
    else 0
  have hg_mem (f : ↥S → Fin 3) :
      IsLogicalAncillaPauli (k := k) (g f) ∧ pauliBinarySupport (g f) = x := by
    have hbin : pauliBinarySupport (g f) = x := by
      funext i
      by_cases hS : i ∈ S
      · have hxi : x i = true := ((Finset.mem_filter.mp hS).2).2
        have hne : g f i ≠ 0 := by
          simp only [g, hS, ↓reduceDIte]
          exact Fin.ne_of_val_ne (Nat.succ_ne_zero _)
        simp [pauliBinarySupport_apply, hne, hxi]
      · by_cases hxi : x i = true
        · simp [pauliBinarySupport_apply, g, hS, hxi]
        · simp [pauliBinarySupport_apply, g, hS, hxi]
    refine ⟨⟨?_, fun i hi ↦ ?_⟩, hbin⟩
    · rcases hx with ⟨i₀, hi₀, hx₀⟩
      have hiS : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀, hx₀⟩
      refine ⟨i₀, hi₀, ?_⟩
      simp only [g, hiS, ↓reduceDIte]
      exact Fin.ne_of_val_ne (Nat.succ_ne_zero _)
    · have hiS : i ∉ S := fun h ↦ by
        have hlt := ((Finset.mem_filter.mp h).2).1
        omega
      by_cases hxi : x i = true
      · right; simp [g, hiS, hxi]
      · left; simp [g, hiS, hxi]
  have hbij :
      (Finset.univ.filter fun ν : Fin n → Fin 4 ↦
          IsLogicalAncillaPauli (k := k) ν ∧ pauliBinarySupport ν = x).card =
        (Finset.univ : Finset (↥S → Fin 3)).card := by
    refine Finset.card_bij (fun ν hν ↦ fun j ↦ ⟨(ν j.1).1 - 1, by
      have h1 := (Finset.mem_filter.mp hν).2.2
      have hj := (Finset.mem_filter.mp j.2).2.2
      have hne : ν j.1 ≠ 0 := by
        have hbj := congrFun h1 j.1
        simpa [pauliBinarySupport_apply, hj] using hbj
      have hv0 : (ν j.1).1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      have hv4 : (ν j.1).1 < 4 := (ν j.1).2
      omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ν₁ hν₁ ν₂ hν₂ heq
      have h1 := (Finset.mem_filter.mp hν₁).2
      have h2 := (Finset.mem_filter.mp hν₂).2
      funext i
      by_cases hiS : i ∈ S
      · have hval := congrArg Fin.val (congrFun heq ⟨i, hiS⟩)
        dsimp only at hval
        have hxi : x i = true := ((Finset.mem_filter.mp hiS).2).2
        have hne1 : ν₁ i ≠ 0 := by
          have := congrFun h1.2 i; simpa [pauliBinarySupport_apply, hxi] using this
        have hne2 : ν₂ i ≠ 0 := by
          have := congrFun h2.2 i; simpa [pauliBinarySupport_apply, hxi] using this
        have hv1 : 1 ≤ (ν₁ i).1 := Nat.pos_of_ne_zero fun h ↦ hne1 (Fin.ext h)
        have hv2 : 1 ≤ (ν₂ i).1 := Nat.pos_of_ne_zero fun h ↦ hne2 (Fin.ext h)
        exact Fin.ext (by omega)
      · by_cases hxi : x i = true
        · have hik : k ≤ (i : ℕ) := by
            by_contra hlt
            exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt, hxi⟩)
          have hne1 : ν₁ i ≠ 0 := by
            have := congrFun h1.2 i; simpa [pauliBinarySupport_apply, hxi] using this
          have hne2 : ν₂ i ≠ 0 := by
            have := congrFun h2.2 i; simpa [pauliBinarySupport_apply, hxi] using this
          have eq1 : ν₁ i = 3 := (h1.1.2 i hik).resolve_left hne1
          have eq2 : ν₂ i = 3 := (h2.1.2 i hik).resolve_left hne2
          rw [eq1, eq2]
        · have hxf : x i = false := Bool.eq_false_iff.mpr hxi
          have eq1 : ν₁ i = 0 := by
            have := congrFun h1.2 i; simpa [pauliBinarySupport_apply, hxf] using this
          have eq2 : ν₂ i = 0 := by
            have := congrFun h2.2 i; simpa [pauliBinarySupport_apply, hxf] using this
          rw [eq1, eq2]
    · intro f _
      refine ⟨g f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_mem f⟩, funext fun j ↦ ?_⟩
      apply Fin.ext
      simp [g, j.2]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rfl

/-- Total count $\sum_{x : x_A \ne 0^k} 3^{w(x_A)} \le 2^{n + k} - 1$ for $k \le n$
(Section 2.3, line 570). -/
lemma sum_three_pow_logicalSupportWeight_le {n k : ℕ} (hk : k ≤ n) :
    (∑ x ∈ Finset.univ.filter (IsNonzeroLogicalSupport (n := n) k),
        (3 : ℝ) ^ logicalSupportWeight k x) ≤ (2 : ℝ) ^ (n + k) - 1 := by
  classical
  have hcard :
      (∑ x ∈ Finset.univ.filter (IsNonzeroLogicalSupport (n := n) k),
          3 ^ logicalSupportWeight k x) =
        (Finset.univ.filter fun ν : Fin n → Fin 4 ↦ IsLogicalAncillaPauli (k := k) ν).card := by
    have hpart :
        (Finset.univ.filter fun ν : Fin n → Fin 4 ↦ IsLogicalAncillaPauli (k := k) ν) =
          (Finset.univ.filter (IsNonzeroLogicalSupport (n := n) k)).biUnion fun x ↦
            Finset.univ.filter fun ν : Fin n → Fin 4 ↦
              IsLogicalAncillaPauli (k := k) ν ∧ pauliBinarySupport ν = x := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨pauliBinarySupport ν, isNonzeroLogicalSupport_pauliBinarySupport h, h, rfl⟩,
        fun ⟨_, _, h, _⟩ ↦ h⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x hx ↦
        (card_filter_isLogicalAncillaPauli_pauliBinarySupport_eq (Finset.mem_filter.mp hx).2).symm
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro ν h1 h2
      exact hxy (((Finset.mem_filter.mp h1).2.2).symm.trans (Finset.mem_filter.mp h2).2.2)
  let emb : (Fin n → Fin 4) → (Fin n → Bool) × (Fin k → Bool) := fun ν ↦
    (fun i ↦ decide ((ν i).1 % 2 = 1), fun j ↦ decide (2 ≤ (ν ⟨j.1, j.2.trans_le hk⟩).1))
  have hinj : Set.InjOn emb
      {ν : Fin n → Fin 4 | ∀ i : Fin n, k ≤ (i : ℕ) → ν i = 0 ∨ ν i = 3} := by
    intro ν₁ h₁ ν₂ h₂ heq
    have heq1 := congrArg Prod.fst heq
    have heq2 := congrArg Prod.snd heq
    funext i
    have hm1 : ((ν₁ i).1 % 2 = 1) ↔ ((ν₂ i).1 % 2 = 1) := by
      have h := congrFun heq1 i
      dsimp [emb] at h
      exact decide_eq_decide.mp h
    by_cases hik : (i : ℕ) < k
    · have hm2 : (2 ≤ (ν₁ i).1) ↔ (2 ≤ (ν₂ i).1) := by
        have h := congrFun heq2 ⟨i.1, hik⟩
        dsimp [emb] at h
        exact decide_eq_decide.mp h
      have hv1 := (ν₁ i).2
      have hv2 := (ν₂ i).2
      exact Fin.ext (by omega)
    · have hge : k ≤ (i : ℕ) := Nat.le_of_not_lt hik
      rcases h₁ i hge with eq1 | eq1 <;> rcases h₂ i hge with eq2 | eq2
      · rw [eq1, eq2]
      · exfalso; rw [eq1, eq2] at hm1; simp at hm1
      · exfalso; rw [eq1, eq2] at hm1; simp at hm1
      · rw [eq1, eq2]
  have hzero_not : (0 : Fin n → Fin 4) ∉
      Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ IsLogicalAncillaPauli (k := k) ν) := by
    intro hmem
    rcases (Finset.mem_filter.mp hmem).2.1 with ⟨i, _, hne⟩
    exact hne rfl
  have hzero_anc : ∀ i : Fin n, k ≤ (i : ℕ) → (0 : Fin n → Fin 4) i = 0 ∨
      (0 : Fin n → Fin 4) i = 3 := fun _ _ ↦ Or.inl rfl
  have hsub_erase :
      ((Finset.univ.filter fun ν : Fin n → Fin 4 ↦ IsLogicalAncillaPauli (k := k) ν).image emb) ⊆
        Finset.univ.erase (emb 0) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨ν, hν, rfl⟩
    have hν_log := (Finset.mem_filter.mp hν).2
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
    have hν0 : ν = 0 := hinj hν_log.2 hzero_anc heq
    subst hν0
    exact hzero_not hν
  have hcard_nat :
      (Finset.univ.filter fun ν : Fin n → Fin 4 ↦ IsLogicalAncillaPauli (k := k) ν).card + 1 ≤
        2 ^ (n + k) := by
    have hcard_img := Finset.card_image_of_injOn
      (s := Finset.univ.filter fun ν : Fin n → Fin 4 ↦ IsLogicalAncillaPauli (k := k) ν)
      (f := emb) (fun ν₁ h₁ ν₂ h₂ h ↦
        hinj (Finset.mem_filter.mp h₁).2.2 (Finset.mem_filter.mp h₂).2.2 h)
    have hle_erase := Finset.card_le_card hsub_erase
    rw [hcard_img, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_bool] at hle_erase
    have hpos : 1 ≤ 2 ^ n * 2 ^ k := Nat.mul_pos (by positivity) (by positivity)
    rw [pow_add]
    omega
  have hnat_sum :
      (∑ x ∈ Finset.univ.filter (IsNonzeroLogicalSupport (n := n) k),
          3 ^ logicalSupportWeight k x) + 1 ≤ 2 ^ (n + k) := by
    rwa [hcard]
  have hreal :
      (∑ x ∈ Finset.univ.filter (IsNonzeroLogicalSupport (n := n) k),
          (3 : ℝ) ^ logicalSupportWeight k x) + 1 ≤ (2 : ℝ) ^ (n + k) := by
    exact_mod_cast hnat_sum
  linarith

/-- Weight-slice bound $\sum_{x : x_A \ne 0^k, w(x) = w} 3^{w(x_A)} \le 3^w \binom{n}{w}$
(sharpening lines 584–586 of Section 2.3). -/
lemma sum_three_pow_logicalSupportWeight_filter_weight_le {n k : ℕ} (w : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
          IsNonzeroLogicalSupport k x ∧ bitStringWeight x = w),
        (3 : ℝ) ^ logicalSupportWeight k x) ≤
      (3 : ℝ) ^ w * (n.choose w : ℝ) := by
  have hle_each : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
      IsNonzeroLogicalSupport k x ∧ bitStringWeight x = w),
      (3 : ℝ) ^ logicalSupportWeight k x ≤ (3 : ℝ) ^ w := fun x hx ↦ by
    have hwx : logicalSupportWeight k x ≤ w :=
      (Finset.mem_filter.mp hx).2.2 ▸ logicalSupportWeight_le_bitStringWeight x
    exact pow_le_pow_right₀ (by norm_num) hwx
  have hsub :
      Finset.univ.filter (fun x : Fin n → Bool ↦
          IsNonzeroLogicalSupport k x ∧ bitStringWeight x = w) ⊆
        Finset.univ.filter (fun x : Fin n → Bool ↦ bitStringWeight x = w) :=
    fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩
  calc
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
          IsNonzeroLogicalSupport k x ∧ bitStringWeight x = w),
        (3 : ℝ) ^ logicalSupportWeight k x)
        ≤ ∑ _x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
            IsNonzeroLogicalSupport k x ∧ bitStringWeight x = w), (3 : ℝ) ^ w :=
          Finset.sum_le_sum hle_each
    _ ≤ ∑ _x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ bitStringWeight x = w),
          (3 : ℝ) ^ w :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (3 : ℝ) ^ w * (n.choose w : ℝ) := by
          rw [Finset.sum_const, card_filter_bitStringWeight_eq, nsmul_eq_mul, mul_comm]

/-! ### 2. Equation `(eq:code-prob)`: Union Bound and Support-Fiber Collapse -/

/-- **Equation `(eq:code-prob)` (Section 2.3, lines 524–539)**:
for even $n$, $k \le n$, any $p_2$ satisfying `UniversalityConditions`, and any depth $T$ and
distance threshold $d$, the probability that $U \sim U_T$ defines an $[n, k]$ stabilizer code of
distance at least $d + 1$ satisfies
$$p_{\mathrm{code}} \ge 1 - \sum_{x : x_A \ne 0^k} 3^{w(x_A)} P^T(w(x), \le d).$$ -/
theorem code_distance_prob_ge_one_sub_weightChainLeProb {n : ℕ} (hn : Even n)
    {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)} (hp₂ : UniversalityConditions p₂)
    {k : ℕ} (hk : k ≤ n) (T d : ℕ) :
    1 - ∑ x ∈ Finset.univ.filter (IsNonzeroLogicalSupport (n := n) k),
          (3 : ℝ) ^ logicalSupportWeight k x *
            weightChainLeProb n (twoBitKernelFromDist p₂) T (bitStringWeight x) d ≤
      (randomMatchingCircuitDist hn p₂ T).toMeasure.real
        {U | HasCodeDistanceAtLeast U k d} := by
  classical
  let μ_dist := randomMatchingCircuitDist hn p₂ T
  let P := μ_dist.toMeasure
  have hP_prob : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure μ_dist
  have hsupp_cliff : ∀ U ∈ μ_dist.support, IsClifford U :=
    fun U hU ↦ isClifford_of_mem_randomMatchingCircuitDist_support hn hp₂.supp_clifford hU
  let A_set := Finset.univ.filter fun ν : Fin n → Fin 4 ↦ IsLogicalAncillaPauli (k := k) ν
  let B_set := Finset.univ.filter fun μ : Fin n → Fin 4 ↦ 1 ≤ pauliWeight μ ∧ pauliWeight μ ≤ d
  let badPair (p : (Fin n → Fin 4) × (Fin n → Fin 4)) :
      Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
    {U | (pauliString p.2 * (U * pauliString p.1 * Uᴴ)).trace ≠ 0}
  let Good : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
    {U | HasCodeDistanceAtLeast U k d}
  have hGood_meas : MeasurableSet Good := measurableSet_hasCodeDistanceAtLeast
  have hcompl_prob :
      P Goodᶜ ≤ P (⋃ p ∈ A_set ×ˢ B_set, badPair p) := by
    rw [PMF.toMeasure_apply μ_dist hGood_meas.compl]
    have hbad_meas (p : (Fin n → Fin 4) × (Fin n → Fin 4)) : MeasurableSet (badPair p) := by
      have hm (a b : Fin n → Fin 2) :
          Measurable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦ U a b := by
        change Measurable fun U : (Fin n → Fin 2) → (Fin n → Fin 2) → ℂ ↦ U a b
        exact (measurable_pi_apply b).comp (measurable_pi_apply a)
      have htr_m : Measurable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦
          (pauliString p.2 * (U * pauliString p.1 * Uᴴ)).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
        refine Finset.measurable_sum _ fun x _ ↦ Finset.measurable_sum _ fun y _ ↦
          measurable_const.mul (Finset.measurable_sum _ fun z _ ↦
            (Finset.measurable_sum _ fun w _ ↦ (hm y w).mul measurable_const).mul
              (continuous_star.measurable.comp (hm x z)))
      exact (measurableSet_singleton (0 : ℂ)).compl.preimage htr_m
    have hunion_meas : MeasurableSet (⋃ p ∈ A_set ×ˢ B_set, badPair p) :=
      MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ ↦ hbad_meas p
    rw [PMF.toMeasure_apply μ_dist hunion_meas]
    refine tsum_le_tsum fun U ↦ ?_
    by_cases hU : U ∈ μ_dist.support
    · have hUc : IsClifford U := hsupp_cliff U hU
      by_cases hUG : U ∈ Good
      · have hnotc : U ∉ Goodᶜ := fun hc ↦ hc hUG
        rw [Set.indicator_of_notMem hnotc]
        exact zero_le
      · have hnot : ¬ HasCodeDistanceAtLeast U k d := hUG
        rw [hasCodeDistanceAtLeast_iff_trace_eq_zero hk hUc] at hnot
        push Not at hnot
        rcases hnot with ⟨ν, hν, μ, h1, hd, htr⟩
        have hp_mem : (ν, μ) ∈ A_set ×ˢ B_set :=
          Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hd⟩⟩
        have hbad_U : U ∈ badPair (ν, μ) := htr
        have hmem_U : U ∈ ⋃ p ∈ A_set ×ˢ B_set, badPair p :=
          Set.mem_iUnion₂.mpr ⟨(ν, μ), hp_mem, hbad_U⟩
        rw [Set.indicator_of_mem (Set.mem_compl hUG), Set.indicator_of_mem hmem_U]
    · have h0 : μ_dist U = 0 := by simpa [PMF.mem_support_iff] using hU
      simp [Set.indicator_apply, h0]
  have hunion_le :
      (P Goodᶜ).toReal ≤
        ∑ ν ∈ A_set, ∑ μ ∈ B_set, secondMomentPauliKernel μ_dist ν μ := by
    have h1 : P Goodᶜ ≤ ∑ p ∈ A_set ×ˢ B_set, P (badPair p) :=
      hcompl_prob.trans (measure_biUnion_finset_le (A_set ×ˢ B_set) badPair)
    have hfin : (∑ p ∈ A_set ×ˢ B_set, P (badPair p)) ≠ ⊤ :=
      ne_of_lt (ENNReal.sum_lt_top.mpr fun p _ ↦ measure_lt_top P _)
    have htoReal := ENNReal.toReal_mono hfin h1
    rw [ENNReal.toReal_sum (fun p _ ↦ measure_ne_top P _), Finset.sum_product] at htoReal
    refine htoReal.trans_eq (Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_)
    exact prob_trace_conj_pauliString_ne_zero_eq_secondMomentPauliKernel hsupp_cliff ν μ
  have hcollapse_μ (ν : Fin n → Fin 4) :
      (∑ μ ∈ B_set, secondMomentPauliKernel μ_dist ν μ) =
        weightChainLeProb n (twoBitKernelFromDist p₂) T (bitStringWeight (pauliBinarySupport ν))
          d := by
    have hB_part :
        B_set =
          (Finset.Icc 1 d).biUnion fun ℓ ↦
            (Finset.univ.filter fun y : Fin n → Bool ↦ bitStringWeight y = ℓ).biUnion fun y ↦
              Finset.univ.filter fun μ : Fin n → Fin 4 ↦ pauliBinarySupport μ = y := by
      ext μ
      simp only [B_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, pauliWeight_eq_bitStringWeight_pauliBinarySupport]
      constructor
      · rintro ⟨h1, hd⟩
        exact ⟨bitStringWeight (pauliBinarySupport μ), ⟨h1, hd⟩,
          pauliBinarySupport μ, rfl, rfl⟩
      · rintro ⟨ℓ, ⟨h1, hd⟩, y, rfl, hμ⟩
        rw [hμ]; exact ⟨h1, hd⟩
    rw [hB_part, Finset.sum_biUnion]
    · rw [weightChainLeProb_def, weightChainIntervalProb_def]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.sum_biUnion]
      · have hinner (y : Fin n → Bool) :
            (∑ μ ∈ Finset.univ.filter (fun μ : Fin n → Fin 4 ↦ pauliBinarySupport μ = y),
                secondMomentPauliKernel μ_dist ν μ) =
              stringChainStepProb (twoBitKernelFromDist p₂) T (pauliBinarySupport ν) y :=
          sum_secondMomentPauliKernel_randomMatchingCircuitDist_eq hn hp₂ T ν y
        rw [Finset.sum_congr rfl fun y _ ↦ hinner y]
        exact sum_stringChainStepProb_eq_weightChainStepProb (twoBitKernelFromDist p₂) T
          (pauliBinarySupport ν) ℓ
      · intro y₁ _ y₂ _ hy
        rw [Function.onFun, Finset.disjoint_left]
        intro μ h1 h2
        exact hy (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
    · intro ℓ₁ _ ℓ₂ _ hℓ
      rw [Function.onFun, Finset.disjoint_left]
      intro μ h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨y₁, hy₁, hμ₁⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨y₂, hy₂, hμ₂⟩
      have hy_eq : y₁ = y₂ :=
        ((Finset.mem_filter.mp hμ₁).2).symm.trans (Finset.mem_filter.mp hμ₂).2
      exact hℓ (((Finset.mem_filter.mp hy₁).2).symm.trans (hy_eq ▸ (Finset.mem_filter.mp hy₂).2))
  have hcollapse_ν :
      (∑ ν ∈ A_set,
          weightChainLeProb n (twoBitKernelFromDist p₂) T (bitStringWeight (pauliBinarySupport ν))
            d) =
        ∑ x ∈ Finset.univ.filter (IsNonzeroLogicalSupport (n := n) k),
          (3 : ℝ) ^ logicalSupportWeight k x *
            weightChainLeProb n (twoBitKernelFromDist p₂) T (bitStringWeight x) d := by
    have hA_part :
        A_set =
          (Finset.univ.filter (IsNonzeroLogicalSupport (n := n) k)).biUnion fun x ↦
            Finset.univ.filter fun ν : Fin n → Fin 4 ↦
              IsLogicalAncillaPauli (k := k) ν ∧ pauliBinarySupport ν = x := by
      ext ν
      simp only [A_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨pauliBinarySupport ν, isNonzeroLogicalSupport_pauliBinarySupport h, h, rfl⟩,
        fun ⟨_, _, h, _⟩ ↦ h⟩
    rw [hA_part, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := (Finset.mem_filter.mp hx).2
      have hconst_x : ∀ ν ∈ Finset.univ.filter (fun ν : Fin n → Fin 4 ↦
          IsLogicalAncillaPauli (k := k) ν ∧ pauliBinarySupport ν = x),
          weightChainLeProb n (twoBitKernelFromDist p₂) T (bitStringWeight (pauliBinarySupport ν))
            d =
          weightChainLeProb n (twoBitKernelFromDist p₂) T (bitStringWeight x) d :=
        fun ν hν ↦ by rw [(Finset.mem_filter.mp hν).2.2]
      rw [Finset.sum_congr rfl hconst_x, Finset.sum_const,
        card_filter_isLogicalAncillaPauli_pauliBinarySupport_eq hx', nsmul_eq_mul]
      push_cast; rfl
    · intro x₁ _ x₂ _ hx
      rw [Function.onFun, Finset.disjoint_left]
      intro ν h1 h2
      exact hx (((Finset.mem_filter.mp h1).2.2).symm.trans (Finset.mem_filter.mp h2).2.2)
  have hprob_compl : P.real Good = 1 - (P Goodᶜ).toReal := by
    have hc : P Goodᶜ = 1 - P Good := prob_compl_eq_one_sub hGood_meas
    rw [Measure.real_def, hc,
      ENNReal.toReal_sub_of_le (prob_le_one (μ := P)) ENNReal.one_ne_top, ENNReal.toReal_one]
    ring
  rw [hprob_compl]
  linarith [hunion_le.trans_eq ((Finset.sum_congr rfl fun ν _ ↦ hcollapse_μ ν).trans hcollapse_ν)]

/-! ### 3. Entropy Inequality Above $x = 1 / 2$ and Theorem 2.3 / Theorem 1.2 -/

/-- For all $x \ge 1 / 2$, $1 \le H_2(x) + \log_2(3)\,x$ under Mathlib's totalized real extension
of `Real.qaryEntropyBase 2`, ensuring that for $d \ge n / 2$ the exponential term
$2^{k - n(1 - H_2(d / n) - \log_2(3)(d / n) - \delta)} \ge 1$ makes the Theorem 2.3 bound
trivially non-positive without needing an extra $d \le n / 2$ hypothesis. -/
lemma one_le_qaryEntropyBase_two_add_mul_logb_three {x : ℝ} (hx : 1 / 2 ≤ x) :
    1 ≤ Real.qaryEntropyBase 2 x + Real.logb 2 3 * x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb3_ge_one : 1 ≤ Real.logb 2 3 := by
    rw [Real.logb, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hqary2_one : Real.qaryEntropyBase 2 1 = 0 := by
    rw [qaryEntropyBase_two_eq]; norm_num
  rcases lt_trichotomy x 1 with hlt1 | rfl | hgt1
  · have hconc := (Real.strictConcaveOn_qaryEntropyBase (q := 2) (by decide)).concaveOn
    have hcomb : (2 * (1 - x)) • (1 / 2 : ℝ) + (2 * x - 1) • (1 : ℝ) = x := by
      simp only [smul_eq_mul]; ring
    have ha : 0 ≤ 2 * (1 - x) := by linarith
    have hb : 0 ≤ 2 * x - 1 := by linarith
    have hab : 2 * (1 - x) + (2 * x - 1) = 1 := by ring
    have hineq := hconc.2 (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) ha hb hab
    rw [hcomb, Real.qaryEntropyBase_two_half, hqary2_one] at hineq
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hineq
    have hx_pos : 0 ≤ x := by linarith
    have hmul3 : x ≤ Real.logb 2 3 * x := by nlinarith
    linarith
  · rw [hqary2_one]
    linarith
  · let g : ℝ → ℝ := fun t ↦ Real.qaryEntropyBase 2 t + Real.logb 2 3 * t
    have hg_cont : Continuous g := by
      dsimp [g]; exact (Real.qaryEntropyBase_continuous 2).add (continuous_const.mul continuous_id)
    have hg_deriv : ∀ t : ℝ, 1 < t →
        HasDerivAt g ((Real.log (3 * (t - 1)) - Real.log t) / Real.log 2) t := fun t ht ↦ by
      have hd1 := Real.hasDerivAt_qaryEntropyBase 2 (by linarith : t ≠ 0) (by linarith : t ≠ 1)
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.logb 2 3 * s) (Real.logb 2 3 * 1) t :=
        (hasDerivAt_id t).const_mul (Real.logb 2 3)
      have hsum : HasDerivAt g
          ((Real.log ((2 : ℝ) - 1) + Real.log (1 - t) - Real.log t) / Real.log 2 +
            Real.logb 2 3 * 1) t := hd1.add hd2
      have hlog1m : Real.log (1 - t) = Real.log (t - 1) := by
        rw [show 1 - t = -(t - 1) by ring, Real.log_neg_eq_log]
      have h3t : Real.log 3 + Real.log (t - 1) = Real.log (3 * (t - 1)) :=
        (Real.log_mul (by norm_num) (by linarith)).symm
      have hderiv_eq :
          (Real.log ((2 : ℝ) - 1) + Real.log (1 - t) - Real.log t) / Real.log 2 +
              Real.logb 2 3 * 1 =
            (Real.log (3 * (t - 1)) - Real.log t) / Real.log 2 := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, zero_add, hlog1m, Real.logb, mul_one]
        field_simp [hlog2_pos.ne']
        rw [show (t - 1) * 3 = 3 * (t - 1) by ring]
        linarith [h3t]
      rwa [hderiv_eq] at hsum
    have hg_val : g (3 / 2) = 1 := by
      dsimp [g]
      rw [qaryEntropyBase_two_eq]
      have h1m : (1 : ℝ) - 3 / 2 = -(1 / 2) := by norm_num
      have hlog_neg : Real.logb 2 (-(1 / 2 : ℝ)) = -1 := by
        rw [Real.logb, Real.log_neg_eq_log, one_div, Real.log_inv]
        field_simp [hlog2_pos.ne']
      have hlog_32 : Real.logb 2 (3 / 2 : ℝ) = Real.logb 2 3 - 1 := by
        rw [Real.logb, Real.logb, Real.log_div (by norm_num) (by norm_num)]
        field_simp [hlog2_pos.ne']
      rw [h1m, hlog_neg, hlog_32]
      ring
    rcases le_or_gt x (3 / 2) with hx_le | hx_gt
    · have hanti : AntitoneOn g (Set.Icc 1 (3 / 2)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 1 (3 / 2)) hg_cont.continuousOn
          (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rw [interior_Icc] at ht
          exact (hg_deriv t ht.1).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at ht
          rw [(hg_deriv t ht.1).deriv]
          refine div_nonpos_of_nonpos_of_nonneg ?_ hlog2_pos.le
          have hle_t : 3 * (t - 1) ≤ t := by linarith [ht.2]
          exact sub_nonpos.mpr (Real.log_le_log (by linarith [ht.1]) hle_t)
      rw [← hg_val]
      exact hanti ⟨hgt1.le, hx_le⟩ ⟨by norm_num, le_rfl⟩ hx_le
    · have hmono : MonotoneOn g (Set.Ici (3 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici (3 / 2)) hg_cont.continuousOn
          (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rw [interior_Ici, Set.mem_Ioi] at ht
          exact (hg_deriv t (by linarith)).differentiableAt.differentiableWithinAt
        · rw [interior_Ici, Set.mem_Ioi] at ht
          rw [(hg_deriv t (by linarith)).deriv]
          refine div_nonneg ?_ hlog2_pos.le
          have hge_t : t ≤ 3 * (t - 1) := by linarith
          exact sub_nonneg.mpr (Real.log_le_log (by linarith) hge_t)
      rw [← hg_val]
      exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx_gt.le) hx_gt.le

/-- **Theorem 2.3 (Code-distance universality for all depths $T \ge c \log n$, Section 2.3,
lines 554–591)**:
let $p_2$ be any two-qubit gate distribution satisfying `UniversalityConditions` (Definition 2.1).
For any $m > 0$ and $\delta > 0$, there exist $c > 0$ and $N \in \mathbb{N}$ such that for all even
$n \ge N$, all $k \le n$, all $d \in \mathbb{N}$, and all circuit depths $T$ with
$T \ge c \log n$, the depth-$T$ random-matching circuit $U \sim U_T$ defines an $[n, k]$ stabilizer
code of distance at least $d + 1$ with probability at least
$$1 - n^{-m} - 2^{k - n(1 - H_2(d / n) - \log_2(3)(d / n) - \delta)}.$$ -/
theorem randomMatchingCircuit_code_distance_universality
    {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)} (hp₂ : UniversalityConditions p₂)
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ c > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
      ∀ {T : ℕ}, c * Real.log n ≤ (T : ℝ) →
        ∀ {k d : ℕ}, k ≤ n →
          1 - (n : ℝ) ^ (-m) -
              (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) -
                Real.logb 2 3 * ((d : ℝ) / n) - δ)) ≤
            (randomMatchingCircuitDist hn p₂ T).toMeasure.real
              {U | HasCodeDistanceAtLeast U k d} := by
  have hK : IsReversibleTwoBitKernel (twoBitKernelFromDist p₂) :=
    isReversibleTwoBitKernel_twoBitKernelFromDist hp₂
  let δ' : ℝ := min (δ / 3) (1 / 8)
  have hδ'_pos : 0 < δ' := by positivity
  have h4_lt_e4 : (4 : ℝ) < Real.exp 4 := by
    have := Real.add_one_le_exp (4 : ℝ); linarith
  obtain ⟨c, hc, N₀, hchain⟩ := weightChainLeProb_le_of_log_le hK (m := m + 2) (β := 4) (δ := δ')
    (by positivity) (by norm_num) hδ'_pos
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n ≥ N₁, (4 : ℝ) ^ n * Real.exp (-4 * (n : ℝ)) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-m) := by
    have hbase_lt : 4 * Real.exp (-4) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 4)]
      exact h4_lt_e4
    have hbase_nn : 0 ≤ 4 * Real.exp (-4) := by positivity
    let M : ℕ := Nat.ceil m
    have hlim := tendsto_pow_const_mul_const_pow_of_lt_one M hbase_nn hbase_lt
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N₁, hN₁⟩ := hlim (1 / 2) (by norm_num)
    refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
    have hn_ge1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_N₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hdist := hN₁ n hn_N₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hnr_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_ge1
    have hnr_pos : (0 : ℝ) < n := by positivity
    have hrpow_le : (n : ℝ) ^ m ≤ (n : ℝ) ^ M := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hnr_ge1 (Nat.le_ceil m)
    have hpow_eq : (4 : ℝ) ^ n * Real.exp (-4 * (n : ℝ)) = (4 * Real.exp (-4)) ^ n := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    have hprod_le : (4 : ℝ) ^ n * Real.exp (-4 * (n : ℝ)) * (n : ℝ) ^ m ≤ 1 / 2 := by
      calc
        (4 : ℝ) ^ n * Real.exp (-4 * (n : ℝ)) * (n : ℝ) ^ m
            = (n : ℝ) ^ m * (4 * Real.exp (-4)) ^ n := by rw [hpow_eq]; ring
        _ ≤ (n : ℝ) ^ M * (4 * Real.exp (-4)) ^ n :=
            mul_le_mul_of_nonneg_right hrpow_le (by positivity)
        _ ≤ 1 / 2 := hdist.le
    have hmul_inv := mul_le_mul_of_nonneg_right hprod_le
      (by positivity : 0 ≤ (n : ℝ) ^ (-m))
    rw [mul_assoc, ← Real.rpow_add hnr_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul_inv
    exact hmul_inv
  let N₂ : ℕ := max N₀ (max N₁ 2)
  refine ⟨c, hc, N₂, fun {n} hn hnN {T} hT {k d} hk ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hnN
  have hn_N₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnN)
  have hn_ge2 : 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnN)
  have hnr_pos : (0 : ℝ) < n := by positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hGood_univ :
        {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ | HasCodeDistanceAtLeast U k 0} =
          Set.univ := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hasCodeDistanceAtLeast_iff]
      intro μ h1 h0; omega
    rw [hGood_univ]
    have hprob_inst : IsProbabilityMeasure (randomMatchingCircuitDist hn p₂ T).toMeasure :=
      PMF.toMeasure.isProbabilityMeasure _
    rw [probReal_univ]
    have hnn1 : 0 ≤ (n : ℝ) ^ (-m) := by positivity
    have hnn2 : 0 ≤ (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase 2 ((0 : ℝ) / n) -
        Real.logb 2 3 * ((0 : ℝ) / n) - δ)) := by positivity
    linarith
  by_cases hd_half : 2 * d ≤ n
  · classical
    let F := Finset.univ.filter (IsNonzeroLogicalSupport (n := n) k)
    let A₁ : ℝ := (4 : ℝ) ^ (δ' * (n : ℝ)) / ((4 : ℝ) ^ n - 1) * (3 : ℝ) ^ d *
      (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n))
    let A₃ : ℝ := Real.exp (-4 * (n : ℝ))
    have h4n_pos : 0 < (4 : ℝ) ^ n - 1 := by
      have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hpoint : ∀ x ∈ F,
        weightChainLeProb n (twoBitKernelFromDist p₂) T (bitStringWeight x) d ≤
          A₁ + ((3 : ℝ) ^ bitStringWeight x * (n.choose (bitStringWeight x) : ℝ))⁻¹ *
            (n : ℝ) ^ (-(m + 2)) + A₃ := fun x hx ↦ by
      have hx' := (Finset.mem_filter.mp hx).2
      have hw1 : 1 ≤ bitStringWeight x := one_le_bitStringWeight_of_isNonzeroLogicalSupport hx'
      have hwn : bitStringWeight x ≤ n := bitStringWeight_le x
      exact hchain hn hn_N₀ hT hw1 hwn hd_pos hd_half
    have hsum_split :
        (∑ x ∈ F, (3 : ℝ) ^ logicalSupportWeight k x *
            weightChainLeProb n (twoBitKernelFromDist p₂) T (bitStringWeight x) d) ≤
          (∑ x ∈ F, (3 : ℝ) ^ logicalSupportWeight k x) * A₁ +
            (∑ x ∈ F, (3 : ℝ) ^ logicalSupportWeight k x *
              (((3 : ℝ) ^ bitStringWeight x * (n.choose (bitStringWeight x) : ℝ))⁻¹ *
                (n : ℝ) ^ (-(m + 2)))) +
            (∑ x ∈ F, (3 : ℝ) ^ logicalSupportWeight k x) * A₃ := by
      have hle :
          (∑ x ∈ F, (3 : ℝ) ^ logicalSupportWeight k x *
              weightChainLeProb n (twoBitKernelFromDist p₂) T (bitStringWeight x) d) ≤
            ∑ x ∈ F, (3 : ℝ) ^ logicalSupportWeight k x *
              (A₁ + ((3 : ℝ) ^ bitStringWeight x * (n.choose (bitStringWeight x) : ℝ))⁻¹ *
                (n : ℝ) ^ (-(m + 2)) + A₃) :=
        Finset.sum_le_sum fun x hx ↦
          mul_le_mul_of_nonneg_left (hpoint x hx) (by positivity)
      refine hle.trans_eq ?_
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hcount_le : (∑ x ∈ F, (3 : ℝ) ^ logicalSupportWeight k x) ≤ (2 : ℝ) ^ (n + k) - 1 :=
      sum_three_pow_logicalSupportWeight_le hk
    have hcount_4n : (∑ x ∈ F, (3 : ℝ) ^ logicalSupportWeight k x) ≤ (4 : ℝ) ^ n := by
      have hnk : n + k ≤ 2 * n := by omega
      have h2_le : (2 : ℝ) ^ (n + k) ≤ (4 : ℝ) ^ n := by
        calc
          (2 : ℝ) ^ (n + k) ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) hnk
          _ = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
      linarith
    have hterm1 :
        (∑ x ∈ F, (3 : ℝ) ^ logicalSupportWeight k x) * A₁ ≤
          (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) -
            Real.logb 2 3 * ((d : ℝ) / n) - δ)) := by
      have hratio : ((2 : ℝ) ^ (n + k) - 1) / ((4 : ℝ) ^ n - 1) ≤
          (2 : ℝ) ^ ((k : ℝ) - (n : ℝ)) := by
        rw [div_le_iff₀ h4n_pos]
        have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (k : ℝ)) := by
          refine Real.one_le_rpow (by norm_num) ?_
          have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
          linarith
        have hprod : ((2 : ℝ) ^ (n + k) - 1) * (2 : ℝ) ^ ((n : ℝ) - (k : ℝ)) ≤
            (4 : ℝ) ^ n - 1 := by
          have hpow1 : (2 : ℝ) ^ (n + k) * (2 : ℝ) ^ ((n : ℝ) - (k : ℝ)) = (4 : ℝ) ^ n := by
            rw [← Real.rpow_natCast 2 (n + k), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            push_cast
            have hexp : (n : ℝ) + (k : ℝ) + ((n : ℝ) - (k : ℝ)) = (2 * n : ℕ) := by
              push_cast; ring
            rw [hexp, Real.rpow_natCast, pow_mul]
            norm_num
          calc
            ((2 : ℝ) ^ (n + k) - 1) * (2 : ℝ) ^ ((n : ℝ) - (k : ℝ))
                = (2 : ℝ) ^ (n + k) * (2 : ℝ) ^ ((n : ℝ) - (k : ℝ)) -
                    (2 : ℝ) ^ ((n : ℝ) - (k : ℝ)) := sub_one_mul _ _
            _ = (4 : ℝ) ^ n - (2 : ℝ) ^ ((n : ℝ) - (k : ℝ)) := by rw [hpow1]
            _ ≤ (4 : ℝ) ^ n - 1 := by linarith
        have hmul_pos : 0 < (2 : ℝ) ^ ((k : ℝ) - (n : ℝ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hprod hmul_pos.le
        have hinv : (2 : ℝ) ^ ((k : ℝ) - (n : ℝ)) *
            (((2 : ℝ) ^ (n + k) - 1) * (2 : ℝ) ^ ((n : ℝ) - (k : ℝ))) =
            (2 : ℝ) ^ (n + k) - 1 := by
          calc
            (2 : ℝ) ^ ((k : ℝ) - (n : ℝ)) *
                (((2 : ℝ) ^ (n + k) - 1) * (2 : ℝ) ^ ((n : ℝ) - (k : ℝ)))
                = ((2 : ℝ) ^ (n + k) - 1) *
                    ((2 : ℝ) ^ ((k : ℝ) - (n : ℝ)) *
                      (2 : ℝ) ^ ((n : ℝ) - (k : ℝ))) := by ring
            _ = ((2 : ℝ) ^ (n + k) - 1) * 1 := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                  show (k : ℝ) - (n : ℝ) + ((n : ℝ) - (k : ℝ)) = 0 by ring, Real.rpow_zero]
            _ = (2 : ℝ) ^ (n + k) - 1 := mul_one _
        rw [hinv] at hmul
        exact hmul
      have h4_pow : (4 : ℝ) ^ (δ' * (n : ℝ)) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) := by
        have h4_eq : (4 : ℝ) ^ (δ' * (n : ℝ)) = (2 : ℝ) ^ (2 * δ' * (n : ℝ)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
        rw [h4_eq]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hδ'_le : 2 * δ' ≤ δ := by
          have : δ' ≤ δ / 3 := min_le_left _ _
          linarith
        exact mul_le_mul_of_nonneg_right hδ'_le (Nat.cast_nonneg n)
      have h3_pow : (3 : ℝ) ^ d = (2 : ℝ) ^ ((n : ℝ) * (Real.logb 2 3 * ((d : ℝ) / n))) := by
        have h3_eq : (3 : ℝ) = (2 : ℝ) ^ Real.logb 2 3 :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
        calc
          (3 : ℝ) ^ d = ((2 : ℝ) ^ Real.logb 2 3) ^ (d : ℝ) := by
              rw [← h3_eq, Real.rpow_natCast]
          _ = (2 : ℝ) ^ (Real.logb 2 3 * (d : ℝ)) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          _ = (2 : ℝ) ^ ((n : ℝ) * (Real.logb 2 3 * ((d : ℝ) / n))) := by
              congr 1; field_simp [hnr_pos.ne']
      have hA₁_nonneg : 0 ≤ A₁ := by dsimp [A₁]; positivity
      calc
        (∑ x ∈ F, (3 : ℝ) ^ logicalSupportWeight k x) * A₁
            ≤ ((2 : ℝ) ^ (n + k) - 1) * A₁ :=
              mul_le_mul_of_nonneg_right hcount_le hA₁_nonneg
        _ = (((2 : ℝ) ^ (n + k) - 1) / ((4 : ℝ) ^ n - 1)) * (4 : ℝ) ^ (δ' * (n : ℝ)) *
              (3 : ℝ) ^ d * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) := by
              dsimp [A₁]; ring
        _ ≤ (2 : ℝ) ^ ((k : ℝ) - (n : ℝ)) * (2 : ℝ) ^ (δ * (n : ℝ)) *
              (2 : ℝ) ^ ((n : ℝ) * (Real.logb 2 3 * ((d : ℝ) / n))) *
              (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) := by
              rw [h3_pow]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul hratio h4_pow (by positivity) (by positivity)
        _ = (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) -
              Real.logb 2 3 * ((d : ℝ) / n) - δ)) := by
              have hpos2 : (0 : ℝ) < 2 := by norm_num
              rw [← Real.rpow_add hpos2, ← Real.rpow_add hpos2, ← Real.rpow_add hpos2]
              congr 1; ring
    have hterm2 :
        (∑ x ∈ F, (3 : ℝ) ^ logicalSupportWeight k x *
            (((3 : ℝ) ^ bitStringWeight x * (n.choose (bitStringWeight x) : ℝ))⁻¹ *
              (n : ℝ) ^ (-(m + 2)))) ≤
          (1 / 2 : ℝ) * (n : ℝ) ^ (-m) := by
      have hF_part :
          F = (Finset.Icc 1 n).biUnion fun w ↦
            Finset.univ.filter fun x : Fin n → Bool ↦
              IsNonzeroLogicalSupport k x ∧ bitStringWeight x = w := by
        ext x
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_Icc]
        exact ⟨fun hx ↦ ⟨bitStringWeight x,
          ⟨one_le_bitStringWeight_of_isNonzeroLogicalSupport hx, bitStringWeight_le x⟩, hx, rfl⟩,
          fun ⟨_, _, hx, _⟩ ↦ hx⟩
      rw [hF_part, Finset.sum_biUnion]
      · have hw_le : ∀ w ∈ Finset.Icc 1 n,
            (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
                  IsNonzeroLogicalSupport k x ∧ bitStringWeight x = w),
                (3 : ℝ) ^ logicalSupportWeight k x *
                  (((3 : ℝ) ^ bitStringWeight x * (n.choose (bitStringWeight x) : ℝ))⁻¹ *
                    (n : ℝ) ^ (-(m + 2)))) ≤ (n : ℝ) ^ (-(m + 2)) := fun w hw ↦ by
          have hw_le_n : w ≤ n := (Finset.mem_Icc.mp hw).2
          have hcw_pos : 0 < (n.choose w : ℝ) := by exact_mod_cast Nat.choose_pos hw_le_n
          have hprod_pos : 0 < (3 : ℝ) ^ w * (n.choose w : ℝ) := by positivity
          have hconst :
              (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
                    IsNonzeroLogicalSupport k x ∧ bitStringWeight x = w),
                  (3 : ℝ) ^ logicalSupportWeight k x *
                    (((3 : ℝ) ^ bitStringWeight x * (n.choose (bitStringWeight x) : ℝ))⁻¹ *
                      (n : ℝ) ^ (-(m + 2)))) =
                (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
                    IsNonzeroLogicalSupport k x ∧ bitStringWeight x = w),
                  (3 : ℝ) ^ logicalSupportWeight k x) *
                  (((3 : ℝ) ^ w * (n.choose w : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 2))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [(Finset.mem_filter.mp hx).2.2]
          rw [hconst]
          have hslice := sum_three_pow_logicalSupportWeight_filter_weight_le (n := n) (k := k) w
          calc
            (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
                  IsNonzeroLogicalSupport k x ∧ bitStringWeight x = w),
                (3 : ℝ) ^ logicalSupportWeight k x) *
                (((3 : ℝ) ^ w * (n.choose w : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 2)))
                ≤ ((3 : ℝ) ^ w * (n.choose w : ℝ)) *
                    (((3 : ℝ) ^ w * (n.choose w : ℝ))⁻¹ * (n : ℝ) ^ (-(m + 2))) :=
                  mul_le_mul_of_nonneg_right hslice (by positivity)
            _ = (n : ℝ) ^ (-(m + 2)) := by
                  rw [← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul]
        calc
          (∑ w ∈ Finset.Icc 1 n,
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
                    IsNonzeroLogicalSupport k x ∧ bitStringWeight x = w),
                (3 : ℝ) ^ logicalSupportWeight k x *
                  (((3 : ℝ) ^ bitStringWeight x * (n.choose (bitStringWeight x) : ℝ))⁻¹ *
                    (n : ℝ) ^ (-(m + 2))))
              ≤ ∑ _w ∈ Finset.Icc 1 n, (n : ℝ) ^ (-(m + 2)) := Finset.sum_le_sum hw_le
          _ = (n : ℝ) * (n : ℝ) ^ (-(m + 2)) := by
                rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
          _ = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-m) := by
                have h1 : (n : ℝ) * (n : ℝ) ^ (-(m + 2)) =
                    (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(m + 2)) := by rw [Real.rpow_one]
                rw [h1, ← Real.rpow_add hnr_pos, ← Real.rpow_add hnr_pos]
                congr 1; ring
          _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-m) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [Real.rpow_neg hnr_pos.le, Real.rpow_one, one_div]
                exact inv_anti₀ (by norm_num) (by exact_mod_cast hn_ge2)
      · intro w₁ _ w₂ _ hw
        rw [Function.onFun, Finset.disjoint_left]
        intro x h1 h2
        exact hw (((Finset.mem_filter.mp h1).2.2).symm.trans (Finset.mem_filter.mp h2).2.2)
    have hterm3 : (∑ x ∈ F, (3 : ℝ) ^ logicalSupportWeight k x) * A₃ ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (-m) := by
      calc
        (∑ x ∈ F, (3 : ℝ) ^ logicalSupportWeight k x) * A₃
            ≤ (4 : ℝ) ^ n * Real.exp (-4 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hcount_4n (by dsimp [A₃]; positivity)
        _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-m) := hN₁ n hn_N₁
    have hprob_ge := code_distance_prob_ge_one_sub_weightChainLeProb hn hp₂ hk T d
    linarith
  · push Not at hd_half
    have hdn_ge_half : (1 / 2 : ℝ) ≤ (d : ℝ) / n := by
      rw [div_le_div_iff₀ (by norm_num) hnr_pos]
      have : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hd_half
      linarith
    have hent_ge1 := one_le_qaryEntropyBase_two_add_mul_logb_three hdn_ge_half
    have hexp_nonneg : 0 ≤ (k : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) -
        Real.logb 2 3 * ((d : ℝ) / n) - δ) := by
      have hparen_le : 1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) -
          Real.logb 2 3 * ((d : ℝ) / n) - δ ≤ 0 := by linarith
      have hmul_le : (n : ℝ) * (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) -
          Real.logb 2 3 * ((d : ℝ) / n) - δ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hnr_pos.le hparen_le
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) *
        (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) - Real.logb 2 3 * ((d : ℝ) / n) - δ)) :=
      Real.one_le_rpow (by norm_num) hexp_nonneg
    have hnm_nn : 0 ≤ (n : ℝ) ^ (-m) := by positivity
    have hprob_nn : 0 ≤ (randomMatchingCircuitDist hn p₂ T).toMeasure.real
        {U | HasCodeDistanceAtLeast U k d} := ENNReal.toReal_nonneg
    linarith

/-! ### 4. Theorem 1.2, Rate–Distance Tradeoff, Corollary 1.3, and Non-Vacuity -/

/-- **Theorem 1.2 (Good stabilizer codes at depth $T = \lceil c \log n \rceil$, Section 1.2,
lines 150–155)**:
under `UniversalityConditions p₂`, depth $T = \lceil c \log n \rceil$ random-matching circuits
produce Clifford encoders of $[n, k]$ stabilizer codes of distance at least $d + 1$ with
probability at least $1 - n^{-m} - 2^{k - n(1 - H_2(d / n) - \log_2(3)(d / n) - \delta)}$. -/
theorem randomMatchingCircuit_good_stabilizer_code
    {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)} (hp₂ : UniversalityConditions p₂)
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ c > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
      (∀ U ∈ (randomMatchingCircuitDist hn p₂ (Nat.ceil (c * Real.log n))).support,
          IsClifford U) ∧
      ∀ {k d : ℕ}, k ≤ n →
        1 - (n : ℝ) ^ (-m) -
            (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) -
              Real.logb 2 3 * ((d : ℝ) / n) - δ)) ≤
          (randomMatchingCircuitDist hn p₂ (Nat.ceil (c * Real.log n))).toMeasure.real
            {U | HasCodeDistanceAtLeast U k d} := by
  obtain ⟨c, hc, N, hmain⟩ := randomMatchingCircuit_code_distance_universality hp₂ hm hδ
  refine ⟨c, hc, N, fun {n} hn hnN ↦ ⟨fun U hU ↦
    isClifford_of_mem_randomMatchingCircuitDist_support hn hp₂.supp_clifford hU,
    fun {k d} hk ↦ hmain hn hnN (Nat.le_ceil _) hk⟩⟩

/-- **Theorem 1.1 [Informal] (Rate–Distance Tradeoff, Section 1.2, lines 141–146)**:
for every fixed $\varepsilon > 0$, there exists $c' > 0$ (depending only on $\varepsilon$, here
$c' = \varepsilon / 2$) such that for any two-qubit Clifford distribution $p_2$ satisfying
`UniversalityConditions p₂` and any polynomial tail exponent $m > 0$, there exist $c > 0$ and
$N \in \mathbb{N}$ (depending only on $\varepsilon, p_2, m$) such that for every even $n \ge N$,
depth $T = \lceil c \log n \rceil$ random-matching circuits are supported on Clifford encoders
and, for every $\rho \in (0, 3 / 4)$ and rate $R \ge 0$ satisfying
$$R \le 1 - H_2(\rho) - \rho \log_2 3 - \varepsilon,$$
produce $[n, \lfloor R n \rfloor]$ stabilizer codes of distance at least
$\lfloor \rho n \rfloor + 1$ with probability at least $1 - n^{-m} - 2^{-c' n}$. -/
theorem randomMatchingCircuit_asymptotic_good_code
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c' > 0,
      ∀ {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)},
        UniversalityConditions p₂ →
        ∀ {m : ℝ}, 0 < m →
          ∃ c > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
            (∀ U ∈ (randomMatchingCircuitDist hn p₂ (Nat.ceil (c * Real.log n))).support,
                IsClifford U) ∧
            ∀ {ρ R : ℝ}, 0 < ρ → ρ < 3 / 4 → 0 ≤ R →
              R ≤ 1 - Real.qaryEntropyBase 2 ρ - Real.logb 2 3 * ρ - ε →
                1 - (n : ℝ) ^ (-m) - (2 : ℝ) ^ (-c' * (n : ℝ)) ≤
                  (randomMatchingCircuitDist hn p₂ (Nat.ceil (c * Real.log n))).toMeasure.real
                    {U | HasCodeDistanceAtLeast U ⌊R * (n : ℝ)⌋₊ ⌊ρ * (n : ℝ)⌋₊} := by
  refine ⟨ε / 2, by positivity, fun {p₂} hp₂ {m} hm ↦ ?_⟩
  obtain ⟨c, hc, N₀, hmain⟩ :=
    randomMatchingCircuit_good_stabilizer_code hp₂ hm (δ := ε / 2) (by positivity)
  refine ⟨c, hc, max N₀ 1, fun {n} hn hnN ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hnN
  have hn_ge1 : 1 ≤ n := le_trans (le_max_right _ _) hnN
  have hnr_pos : (0 : ℝ) < n := by positivity
  obtain ⟨hcliff, hprob⟩ := hmain hn hn_N₀
  refine ⟨hcliff, fun {ρ R} hρ_pos hρ_lt hR_nn hGV ↦ ?_⟩
  have hρ_half : ρ < 1 / 2 := by
    by_contra hge
    have h1 := one_le_qaryEntropyBase_two_add_mul_logb_three (le_of_not_gt hge)
    linarith
  have hent_pos : 0 ≤ Real.qaryEntropyBase 2 ρ :=
    Real.qaryEntropyBase_nonneg 2 hρ_pos.le (hρ_lt.le.trans (by norm_num))
  have hlog3_nn : 0 ≤ Real.logb 2 3 :=
    Real.logb_nonneg (by norm_num) (by norm_num)
  have hR_le_one : R ≤ 1 := by nlinarith
  have hk_le_n : ⌊R * (n : ℝ)⌋₊ ≤ n := by
    refine Nat.floor_le_of_le ?_
    calc
      R * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hR_le_one hnr_pos.le
      _ = (n : ℝ) := one_mul _
  have hdn_le_ρ : (⌊ρ * (n : ℝ)⌋₊ : ℝ) / n ≤ ρ := by
    rw [div_le_iff₀ hnr_pos, mul_comm]
    exact Nat.floor_le (by positivity)
  have hdn_nn : 0 ≤ (⌊ρ * (n : ℝ)⌋₊ : ℝ) / n := by positivity
  have hmono_ent :
      Real.qaryEntropyBase 2 ((⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) ≤ Real.qaryEntropyBase 2 ρ := by
    have hsm := (Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)).monotoneOn
    refine hsm ⟨hdn_nn, ?_⟩ ⟨hρ_pos.le, ?_⟩ hdn_le_ρ
    · have : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      linarith [hdn_le_ρ, hρ_half]
    · have : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      linarith [hρ_half]
  have hmono_lin : Real.logb 2 3 * ((⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) ≤ Real.logb 2 3 * ρ :=
    mul_le_mul_of_nonneg_left hdn_le_ρ hlog3_nn
  have hk_le_Rn : (⌊R * (n : ℝ)⌋₊ : ℝ) ≤ R * (n : ℝ) := Nat.floor_le (by positivity)
  have hexp_le :
      (⌊R * (n : ℝ)⌋₊ : ℝ) - (n : ℝ) *
          (1 - Real.qaryEntropyBase 2 ((⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) -
            Real.logb 2 3 * ((⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) - ε / 2) ≤
        -(ε / 2) * (n : ℝ) := by
    have hgap : R - (1 - Real.qaryEntropyBase 2 ((⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) -
        Real.logb 2 3 * ((⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) - ε / 2) ≤ -(ε / 2) := by
      linarith
    have hmul_n := mul_le_mul_of_nonneg_right hgap hnr_pos.le
    linarith [show (R - (1 - Real.qaryEntropyBase 2 ((⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) -
      Real.logb 2 3 * ((⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) - ε / 2)) * (n : ℝ) =
      R * (n : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase 2 ((⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) -
      Real.logb 2 3 * ((⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) - ε / 2) by ring]
  have hpow2_le :
      (2 : ℝ) ^ ((⌊R * (n : ℝ)⌋₊ : ℝ) - (n : ℝ) *
          (1 - Real.qaryEntropyBase 2 ((⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) -
            Real.logb 2 3 * ((⌊ρ * (n : ℝ)⌋₊ : ℝ) / n) - ε / 2)) ≤
        (2 : ℝ) ^ (-(ε / 2) * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hprob_kd := hprob hk_le_n (d := ⌊ρ * (n : ℝ)⌋₊)
  linarith

end Papers.arxiv_2608_18536


