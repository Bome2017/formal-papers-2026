module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.LiftingAndSix
public import Mathlib.Algebra.Algebra.Rat

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Cluster Families and Power Appending

Proofs of the exact `(k + 1)`-letter cluster family `M_q(A) = q * L_k(q)` (`M-thm:cluster-k`),
its five-letter specialization (`M-thmG`, `M-thm:cluster-model`), and the power-appending lemma
`M_q(T ∪ {q C}) = q * M_q(T)` (`M-lem:append-qmax`) from Section 9 (`M-sec:cluster`) of
Enkai Zhang, *Sharp order-preserving integer models for short additive equalities*
(`arXiv:2609.08915`).

## Main declarations

- `exists_rationally_independent_strictMono_Ioo`.
- `clusterCoreReal`, `clusterFamily`, `clusterRel`, `clusterModel`, `cluster_family_exact`
  (`M-thm:cluster-k`), `cluster_five_exact`, `theorem_G` (`M-thmG`, `M-thm:cluster-model`).
- `appendQMax`, `appendQMaxInt`, `appendQMaxRel`, `append_qmax_exact`,
  `universalModelDiam_mul_le_succ` (`M-lem:append-qmax`).

## Source correspondence

- `M-thm:cluster-k` (lines 1447–1479): `cluster_family_exact`.
- `M-thmG`, `M-thm:cluster-model` (lines 166–169, 1483–1507): `cluster_five_exact`, `theorem_G`.
- `M-lem:append-qmax` (lines 1514–1547): `append_qmax_exact`, `universalModelDiam_mul_le_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08915

section RationalIndependenceExistence

/-- Non-vacuity of rational-independence hypotheses: for every `d : ℕ`, there exist strictly
increasing reals `0 < θ_0 < ⋯ < θ_{d-1} < 1` such that `(1, θ_0, …, θ_{d-1})` is `ℚ`-linearly
independent. -/
theorem exists_rationally_independent_strictMono_Ioo (d : ℕ) :
    ∃ θ : Fin d → ℝ,
      StrictMono θ ∧ (∀ i : Fin d, 0 < θ i ∧ θ i < 1) ∧
      LinearIndependent ℚ (Fin.cons (1 : ℝ) θ) := by
  induction d with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ Fin.eq_zero i ▸ ?_
    rw [Fin.sum_univ_one, Fin.cons_zero, Rat.smul_def, mul_one, Rat.cast_eq_zero] at hc
    exact hc
  | succ d ih =>
    obtain ⟨θ₀, hsm₀, hbd₀, hli₀⟩ := ih
    let v₀ : Fin (d + 1) → ℝ := Fin.cons (1 : ℝ) θ₀
    let low : ℝ := if hd : d = 0 then 0 else θ₀ ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
    have hlow_nn : 0 ≤ low := by
      dsimp [low]; split_ifs with hd
      · exact le_rfl
      · exact (hbd₀ _).1.le
    have hlow_lt : low < 1 := by
      dsimp [low]; split_ifs with hd
      · exact zero_lt_one
      · exact (hbd₀ _).2
    let S : Set ℝ := Set.range (fun c : Fin (d + 1) → ℚ ↦ ∑ k : Fin (d + 1), c k • v₀ k)
    have hS_cnt : S.Countable := Set.countable_range _
    have hIoo_ncnt : ¬ (Set.Ioo low 1).Countable := by
      rw [Cardinal.Real.Ioo_countable_iff]; linarith
    have hdiff_ne : (Set.Ioo low 1 \ S).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun he ↦ hIoo_ncnt (hS_cnt.mono (Set.sdiff_eq_empty.mp he))
    obtain ⟨x, ⟨hx_gt, hx_lt⟩, hx_out⟩ := hdiff_ne
    let θ : Fin (d + 1) → ℝ := Fin.snoc θ₀ x
    have hbd : ∀ i : Fin (d + 1), 0 < θ i ∧ θ i < 1 := fun i ↦
      Fin.lastCases (by simp [θ, lt_of_le_of_lt hlow_nn hx_gt, hx_lt])
        (fun j ↦ by simp [θ, hbd₀ j]) i
    have hsm : StrictMono θ := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
      rcases d with _ | d'
      · exact Fin.elim0 i
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have h1 : θ (Fin.last d').castSucc = θ₀ (Fin.last d') := by simp [θ]
          have h2 : θ (Fin.last d').succ = x := by
            change (Fin.snoc θ₀ x : Fin (d' + 2) → ℝ) (Fin.last (d' + 1)) = x; simp
          have hlow_eq : low = θ₀ (Fin.last d') := by simp [low, Fin.last]
          rw [h1, h2, ← hlow_eq]; exact hx_gt
        · have h1 : θ j.castSucc.castSucc = θ₀ j.castSucc := by simp [θ]
          have h2 : θ j.castSucc.succ = θ₀ j.succ := by
            change (Fin.snoc θ₀ x : Fin (d' + 2) → ℝ) j.succ.castSucc = θ₀ j.succ
            exact Fin.snoc_castSucc _ _ _
          rw [h1, h2]; exact hsm₀ j.castSucc_lt_succ
    have hcons_eq : (Fin.cons (1 : ℝ) θ : Fin (d + 2) → ℝ) = (Fin.snoc v₀ x : Fin (d + 2) → ℝ) := by
      ext k; refine Fin.cases ?_ (fun j ↦ ?_) k
      · change (1 : ℝ) = (Fin.snoc v₀ x : Fin (d + 2) → ℝ) (0 : Fin (d + 1)).castSucc
        simp [v₀]
      · refine Fin.lastCases ?_ (fun m ↦ ?_) j
        · change θ (Fin.last d) = (Fin.snoc v₀ x : Fin (d + 2) → ℝ) (Fin.last (d + 1))
          simp [θ]
        · change θ m.castSucc = (Fin.snoc v₀ x : Fin (d + 2) → ℝ) m.succ.castSucc
          rw [Fin.snoc_castSucc]; simp [θ, v₀]
    refine ⟨θ, hsm, hbd, ?_⟩
    rw [hcons_eq, Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hclast : c (Fin.last (d + 1)) = 0 := by
      by_contra hne
      apply hx_out
      refine ⟨fun k ↦ -(c k.castSucc / c (Fin.last (d + 1))), ?_⟩
      have hneR : (c (Fin.last (d + 1)) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      have hsumR : (∑ k : Fin (d + 1), (c k.castSucc : ℝ) * v₀ k) +
          (c (Fin.last (d + 1)) : ℝ) * x = 0 := by
        simpa [Rat.smul_def] using hc
      simp only [Rat.smul_def, Rat.cast_neg, Rat.cast_div]
      calc ∑ k : Fin (d + 1), -((c k.castSucc : ℝ) / (c (Fin.last (d + 1)) : ℝ)) * v₀ k
          = -(∑ k : Fin (d + 1), (c k.castSucc : ℝ) * v₀ k) / (c (Fin.last (d + 1)) : ℝ) := by
            rw [div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_inv]; ring
        _ = x := by rw [div_eq_iff hneR]; linarith
    rw [hclast, zero_smul, add_zero] at hc
    have hc_init := Fintype.linearIndependent_iff.mp hli₀ (fun k ↦ c k.castSucc) hc
    intro k
    exact Fin.lastCases hclast hc_init k

end RationalIndependenceExistence

section ClusterFamilies

/-- Real `(d + 2)`-letter core `![0, θ_0, …, θ_{d-1}, 1]` underlying `clusterFamily`. -/
def clusterCoreReal {d : ℕ} (θ : Fin d → ℝ) : Fin (d + 2) → ℝ :=
  Fin.cons 0 (Fin.snoc θ 1)

/-- Definitional unfolding of `clusterCoreReal`. -/
theorem clusterCoreReal_def {d : ℕ} (θ : Fin d → ℝ) :
    clusterCoreReal θ = Fin.cons 0 (Fin.snoc θ 1) := rfl

/-- The `(d + 3)`-letter cluster alphabet `{0, q - 1, q - 1 + θ_0, …, q - 1 + θ_{d-1}, q}` of
`M-thm:cluster-k` (`k = d + 2`). -/
def clusterFamily {d : ℕ} (q : ℕ) (θ : Fin d → ℝ) : Fin (d + 3) → ℝ :=
  Fin.cons 0 (fun x ↦ ((q : ℝ) - 1) + clusterCoreReal θ x)

/-- Definitional unfolding of `clusterFamily`. -/
theorem clusterFamily_def {d : ℕ} (q : ℕ) (θ : Fin d → ℝ) :
    clusterFamily q θ = Fin.cons 0 (fun x ↦ ((q : ℝ) - 1) + clusterCoreReal θ x) := rfl

/-- The unique primitive short relation `(1, -q, 0, …, 0, q - 1)` of `clusterFamily q θ`. -/
def clusterRel (d q : ℕ) : Fin (d + 3) → ℤ :=
  Fin.cons 1 (Fin.cons (-(q : ℤ)) (Fin.snoc 0 ((q : ℤ) - 1)))

/-- Definitional unfolding of `clusterRel`. -/
theorem clusterRel_def (d q : ℕ) :
    clusterRel d q = Fin.cons 1 (Fin.cons (-(q : ℤ)) (Fin.snoc 0 ((q : ℤ) - 1))) := rfl

/-- Integer cluster model `{0, (q - 1) c, (q - 1) c + a_1, …, q c}` built from a core alphabet
`S_core : Fin (d + 2) → ℤ` with maximum `c = S_core (Fin.last (d + 1))`. -/
def clusterModel {d : ℕ} (q : ℕ) (S_core : Fin (d + 2) → ℤ) : Fin (d + 3) → ℤ :=
  Fin.cons 0 (fun x ↦ ((q : ℤ) - 1) * S_core (Fin.last (d + 1)) + S_core x)

/-- Definitional unfolding of `clusterModel`. -/
theorem clusterModel_def {d : ℕ} (q : ℕ) (S_core : Fin (d + 2) → ℤ) :
    clusterModel q S_core =
      Fin.cons 0 (fun x ↦ ((q : ℤ) - 1) * S_core (Fin.last (d + 1)) + S_core x) := rfl

private lemma strictMono_clusterCoreReal {d : ℕ} {θ : Fin d → ℝ} (hθ_sm : StrictMono θ)
    (hθ_bd : ∀ i : Fin d, 0 < θ i ∧ θ i < 1) : StrictMono (clusterCoreReal θ) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun x ↦ ?_
  rcases d with _ | d'
  · fin_cases x
    change (0 : ℝ) < (Fin.snoc θ 1 : Fin 1 → ℝ) (Fin.last 0)
    rw [Fin.snoc_last]; exact zero_lt_one
  · refine Fin.cases ?_ (fun y ↦ ?_) x
    · change (0 : ℝ) < (Fin.snoc θ 1 : Fin (d' + 2) → ℝ) (0 : Fin (d' + 1)).castSucc
      rw [Fin.snoc_castSucc]; exact (hθ_bd 0).1
    · change (Fin.snoc θ 1 : Fin (d' + 2) → ℝ) y.castSucc <
        (Fin.snoc θ 1 : Fin (d' + 2) → ℝ) y.succ
      rw [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun z ↦ ?_) y
      · change θ (Fin.last d') < (Fin.snoc θ 1 : Fin (d' + 2) → ℝ) (Fin.last (d' + 1))
        rw [Fin.snoc_last]; exact (hθ_bd _).2
      · change θ z.castSucc < (Fin.snoc θ 1 : Fin (d' + 2) → ℝ) z.succ.castSucc
        rw [Fin.snoc_castSucc]; exact hθ_sm z.castSucc_lt_succ

private lemma hasNoShortRel_clusterCoreReal {d : ℕ} (q : ℕ) {θ : Fin d → ℝ}
    (hθ_sm : StrictMono θ) (hθ_bd : ∀ i : Fin d, 0 < θ i ∧ θ i < 1)
    (hθ_li : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) :
    HasNoShortRel q (clusterCoreReal θ) := by
  refine ⟨strictMono_clusterCoreReal hθ_sm hθ_bd, fun η hbal _ hdot ↦ ?_⟩
  rw [dotReal_def, Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hdot
  simp only [clusterCoreReal, Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ,
    Fin.snoc_castSucc, Fin.snoc_last, mul_one] at hdot
  rw [Fin.succ_last] at hdot
  let cQ : Fin (d + 1) → ℚ := Fin.cons (η (Fin.last (d + 1)) : ℚ) fun i ↦ (η i.castSucc.succ : ℚ)
  let vR : Fin (d + 1) → ℝ := Fin.cons (1 : ℝ) θ
  have hlin : ∑ k : Fin (d + 1), cQ k • vR k = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [cQ, vR, Fin.cons_zero, Fin.cons_succ, Rat.smul_def, Rat.cast_intCast, mul_one]
    linarith
  have hc0 := Fintype.linearIndependent_iff.mp hθ_li cQ hlin
  have hlast : η (Fin.last (d + 1)) = 0 := by simpa [cQ] using hc0 0
  have hmid : ∀ i : Fin d, η i.castSucc.succ = 0 := fun i ↦ by simpa [cQ] using hc0 i.succ
  have h0 : η 0 = 0 := by
    have hs := (isBalanced_iff η).mp hbal
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last, hlast,
      Finset.sum_eq_zero (fun i _ ↦ hmid i), add_zero, add_zero] at hs
    exact hs
  ext x
  refine Fin.cases h0 (fun y ↦ Fin.lastCases hlast hmid y) x

private lemma strictMono_clusterFamily {d q : ℕ} (hq : 2 ≤ q) {θ : Fin d → ℝ}
    (hθ_sm : StrictMono θ) (hθ_bd : ∀ i : Fin d, 0 < θ i ∧ θ i < 1) :
    StrictMono (clusterFamily q θ) := by
  have hcore := strictMono_clusterCoreReal hθ_sm hθ_bd
  refine Fin.strictMono_iff_lt_succ.mpr fun x ↦ ?_
  refine Fin.cases ?_ (fun y ↦ ?_) x
  · change (0 : ℝ) < ((q : ℝ) - 1) + clusterCoreReal θ 0
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    simp [clusterCoreReal]; linarith
  · change ((q : ℝ) - 1) + clusterCoreReal θ y.castSucc < ((q : ℝ) - 1) + clusterCoreReal θ y.succ
    linarith [hcore y.castSucc_lt_succ]

private lemma isBalanced_clusterRel (d q : ℕ) : IsBalanced (clusterRel d q) := by
  rw [isBalanced_iff, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [clusterRel]; ring

private lemma balancedMass_clusterRel (d : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    balancedMass (clusterRel d q) = q := by
  rw [balancedMass_def, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [clusterRel]; omega

private lemma alphabetGcd_clusterRel (d q : ℕ) : alphabetGcd (clusterRel d q) = 1 := by
  rw [alphabetGcd_def]
  exact Nat.dvd_one.mp (by
    simpa [clusterRel] using
      Finset.gcd_dvd (f := fun i : Fin (d + 3) ↦ (clusterRel d q i).natAbs) (Finset.mem_univ 0))

private lemma dotReal_clusterFamily_clusterRel {d : ℕ} (q : ℕ) (θ : Fin d → ℝ) :
    dotReal (clusterFamily q θ) (clusterRel d q) = 0 := by
  rw [dotReal_def, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hlast : clusterFamily q θ (Fin.last (d + 2)) = (q : ℝ) := by
    change ((q : ℝ) - 1) + clusterCoreReal θ (Fin.last (d + 1)) = (q : ℝ)
    simp [clusterCoreReal]
  have h1 : clusterFamily q θ (0 : Fin (d + 2)).succ = (q : ℝ) - 1 := by
    change ((q : ℝ) - 1) + clusterCoreReal θ 0 = (q : ℝ) - 1
    simp [clusterCoreReal]
  simp only [clusterRel, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
    Pi.zero_apply, Int.cast_zero, Int.cast_one, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Fin.succ_last, Fin.succ_last]
  have h0 : clusterFamily q θ 0 = 0 := rfl
  rw [h0, h1, hlast]; push_cast; ring

private lemma eq_zsmul_clusterRel_of_dotReal_eq_zero {d q : ℕ} {θ : Fin d → ℝ}
    (hθ_li : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ))
    {γ : Fin (d + 3) → ℤ} (hbal : IsBalanced γ) (hdot : dotReal (clusterFamily q θ) γ = 0) :
    γ = γ 0 • clusterRel d q := by
  have htail_sum : ∑ x : Fin (d + 2), γ x.succ = -γ 0 := by
    have hs := (isBalanced_iff γ).mp hbal
    rw [Fin.sum_univ_succ] at hs; omega
  have hdot_exp : (-(γ 0 : ℝ)) * ((q : ℝ) - 1) +
      (∑ i : Fin d, (γ i.castSucc.succ.succ : ℝ) * θ i) +
      (γ (Fin.last (d + 2)) : ℝ) = 0 := by
    rw [dotReal_def, Fin.sum_univ_succ] at hdot
    have h0 : clusterFamily q θ 0 = 0 := rfl
    rw [h0, mul_zero, zero_add] at hdot
    have hsplit : ∑ x : Fin (d + 2), (γ x.succ : ℝ) * clusterFamily q θ x.succ =
        (∑ x : Fin (d + 2), (γ x.succ : ℝ)) * ((q : ℝ) - 1) +
          ∑ x : Fin (d + 2), (γ x.succ : ℝ) * clusterCoreReal θ x := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        change (γ x.succ : ℝ) * (((q : ℝ) - 1) + clusterCoreReal θ x) = _; ring
    have htsR : ∑ x : Fin (d + 2), (γ x.succ : ℝ) = -(γ 0 : ℝ) := by exact_mod_cast htail_sum
    have hcore_sum : ∑ x : Fin (d + 2), (γ x.succ : ℝ) * clusterCoreReal θ x =
        (∑ i : Fin d, (γ i.castSucc.succ.succ : ℝ) * θ i) + (γ (Fin.last (d + 2)) : ℝ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [clusterCoreReal, Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ,
        Fin.snoc_castSucc, Fin.snoc_last, mul_one]
      rfl
    rw [hsplit, htsR, hcore_sum] at hdot
    linarith
  let cQ : Fin (d + 1) → ℚ :=
    Fin.cons ((γ (Fin.last (d + 2)) - γ 0 * ((q : ℤ) - 1) : ℤ) : ℚ)
      fun i ↦ (γ i.castSucc.succ.succ : ℚ)
  let vR : Fin (d + 1) → ℝ := Fin.cons (1 : ℝ) θ
  have hlin : ∑ k : Fin (d + 1), cQ k • vR k = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [cQ, vR, Fin.cons_zero, Fin.cons_succ, Rat.smul_def, Rat.cast_intCast, mul_one]
    push_cast at hdot_exp ⊢; linarith
  have hc0 := Fintype.linearIndependent_iff.mp hθ_li cQ hlin
  have hlast : γ (Fin.last (d + 2)) = γ 0 * ((q : ℤ) - 1) := by
    have hQ : ((γ (Fin.last (d + 2)) - γ 0 * ((q : ℤ) - 1) : ℤ) : ℚ) = 0 := by
      simpa [cQ] using hc0 0
    have hz : γ (Fin.last (d + 2)) - γ 0 * ((q : ℤ) - 1) = 0 := by exact_mod_cast hQ
    omega
  have hmid : ∀ i : Fin d, γ i.castSucc.succ.succ = 0 := fun i ↦ by simpa [cQ] using hc0 i.succ
  have h1 : γ (0 : Fin (d + 2)).succ = -(γ 0 * (q : ℤ)) := by
    have hs := htail_sum
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hs
    have hm0 : ∑ i : Fin d, γ i.castSucc.succ.succ = 0 := Finset.sum_eq_zero fun i _ ↦ hmid i
    rw [hm0, zero_add] at hs
    have hl_eq : γ (Fin.last d).succ.succ = γ 0 * ((q : ℤ) - 1) := hlast
    rw [hl_eq] at hs
    linarith
  ext y
  refine Fin.cases (by simp [clusterRel]) (fun x ↦ ?_) y
  refine Fin.cases (by rw [h1]; simp [clusterRel]) (fun z ↦ ?_) x
  refine Fin.lastCases ?_ (fun i ↦ ?_) z
  · change γ (Fin.last (d + 2)) = γ 0 * (Fin.snoc 0 ((q : ℤ) - 1) : Fin (d + 1) → ℤ) (Fin.last d)
    rw [hlast, Fin.snoc_last]
  · change γ i.castSucc.succ.succ =
      γ 0 * (Fin.snoc 0 ((q : ℤ) - 1) : Fin (d + 1) → ℤ) i.castSucc
    rw [hmid i, Fin.snoc_castSucc]; simp

private lemma zeroProfile_clusterFamily {d q : ℕ} (hq : 1 ≤ q) {θ : Fin d → ℝ}
    (hθ_li : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) (γ : Fin (d + 3) → ℤ) :
    γ ∈ zeroProfile q (clusterFamily q θ) ↔
      γ = 0 ∨ γ = clusterRel d q ∨ γ = -clusterRel d q := by
  constructor
  · rintro ⟨hbal, hmass, hdot⟩
    have hγ_eq := eq_zsmul_clusterRel_of_dotReal_eq_zero hθ_li hbal hdot
    set k := γ 0
    have hmass_k : k.natAbs * q ≤ q := by
      have hnat_mul : ∀ m : ℕ, balancedMass ((m : ℤ) • clusterRel d q) = m * q := fun m ↦ by
        calc balancedMass ((m : ℤ) • clusterRel d q)
            = m * balancedMass (clusterRel d q) := by
              rw [balancedMass_def, balancedMass_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [Pi.smul_apply, smul_eq_mul]
              rcases le_or_gt 0 (clusterRel d q i) with hi | hi
              · exact (Int.toNat_mul (by omega) hi).trans (by simp)
              · rw [Int.toNat_of_nonpos hi.le, mul_zero,
                  Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega) hi.le)]
          _ = m * q := by rw [balancedMass_clusterRel d hq]
      have hm_eq : balancedMass (k • clusterRel d q) = k.natAbs * q := by
        rcases lt_trichotomy k 0 with hk_neg | hk0 | hk_pos
        · have hbal_k : IsBalanced (k • clusterRel d q) := hγ_eq ▸ hbal
          have hk' : -k = (k.natAbs : ℤ) := by omega
          have hneg : -(k • clusterRel d q) = (-k) • clusterRel d q := by ext i; simp
          rw [← hbal_k.balancedMass_neg_eq, hneg]
          conv_lhs => rw [hk']
          exact hnat_mul k.natAbs
        · rw [hk0]; simp
        · have hk' : k = (k.natAbs : ℤ) := by omega
          conv_lhs => rw [hk']
          exact hnat_mul k.natAbs
      rw [← hm_eq, ← hγ_eq]; exact hmass
    have hk_le1 : k.natAbs ≤ 1 := by nlinarith
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = -1) with hk0 | hk1 | hkn1
    · left; rw [hγ_eq, hk0, zero_smul]
    · right; left; rw [hγ_eq, hk1, one_smul]
    · right; right; rw [hγ_eq, hkn1, neg_one_smul]
  · have hmem : clusterRel d q ∈ zeroProfile q (clusterFamily q θ) :=
      ⟨isBalanced_clusterRel d q, (balancedMass_clusterRel d hq).le,
        dotReal_clusterFamily_clusterRel q θ⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨(isBalanced_iff 0).mpr (by simp), by simp, by simp⟩
    · exact hmem
    · exact ⟨hmem.1.neg, by rw [hmem.1.balancedMass_neg_eq]; exact hmem.2.1,
        by rw [dotReal_neg_right, hmem.2.2, neg_zero]⟩

private lemma shortRelRank_clusterFamily {d q : ℕ} (hq : 1 ≤ q) {θ : Fin d → ℝ}
    (hθ_li : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) :
    shortRelRank q (clusterFamily q θ) = 1 := by
  let δ := clusterRel d q
  have hδ_mem : δ ∈ zeroProfile q (clusterFamily q θ) :=
    (zeroProfile_clusterFamily hq hθ_li δ).mpr (Or.inr (Or.inl rfl))
  have hd_ne : (fun j : Fin (d + 2) ↦ (deleteZero δ j : ℚ)) ≠ 0 := fun hz ↦ by
    have h0 : deleteZero δ 0 = 0 := Int.cast_eq_zero.mp (congrFun hz 0)
    simp [δ, clusterRel, deleteZero_apply] at h0; omega
  have hsub : shortRelSubspace q (clusterFamily q θ) =
      Submodule.span ℚ {fun j : Fin (d + 2) ↦ (deleteZero δ j : ℚ)} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (deleteZero_mem_shortRelSubspace hδ_mem)))
    rw [shortRelSubspace_def, Submodule.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    rcases (zeroProfile_clusterFamily hq hθ_li γ).mp hγ with rfl | rfl | rfl
    · refine Submodule.mem_span_singleton.mpr ⟨0, ?_⟩; ext j; simp [deleteZero_apply]
    · exact Submodule.mem_span_singleton_self _
    · refine Submodule.mem_span_singleton.mpr ⟨-1, ?_⟩; ext j; simp [δ, deleteZero_apply]
  rw [shortRelRank_def, hsub, finrank_span_singleton hd_ne]

private lemma isOrderModel_clusterModel {d q : ℕ} (hq : 2 ≤ q)
    {θ : Fin d → ℝ} (hθ_sm : StrictMono θ) (hθ_bd : ∀ i : Fin d, 0 < θ i ∧ θ i < 1)
    (hθ_li : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ))
    {S_core : Fin (d + 2) → ℤ} (hSc0 : S_core 0 = 0) (hSc : HasNoShortRelInt q S_core) :
    IsOrderModel q (clusterFamily q θ) (clusterModel q S_core) := by
  have hSc_sm : StrictMono S_core := hSc.1
  set c : ℤ := S_core (Fin.last (d + 1))
  have hc_pos : 1 ≤ c := by
    have hlt : S_core 0 < S_core (Fin.last (d + 1)) := hSc_sm (Fin.pos_iff_ne_zero.mpr (by
      intro h0; have := congrArg Fin.val h0; simp at this))
    rw [hSc0] at hlt; omega
  let S := clusterModel q S_core
  have hS_sm : StrictMono S := by
    refine Fin.strictMono_iff_lt_succ.mpr fun y ↦ ?_
    refine Fin.cases ?_ (fun x ↦ ?_) y
    · change (0 : ℤ) < ((q : ℤ) - 1) * c + S_core 0
      rw [hSc0, add_zero]
      have : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
      nlinarith
    · change ((q : ℤ) - 1) * c + S_core x.castSucc < ((q : ℤ) - 1) * c + S_core x.succ
      linarith [hSc_sm x.castSucc_lt_succ]
  have hdot_rel : dotInt S (clusterRel d q) = 0 := by
    rw [dotInt_def, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hS0 : S 0 = 0 := rfl
    have hS1 : S (0 : Fin (d + 2)).succ = ((q : ℤ) - 1) * c := by
      change ((q : ℤ) - 1) * c + S_core 0 = ((q : ℤ) - 1) * c; rw [hSc0, add_zero]
    have hSl : S (Fin.last (d + 2)) = (q : ℤ) * c := by
      change ((q : ℤ) - 1) * c + S_core (Fin.last (d + 1)) = (q : ℤ) * c; dsimp [c]; ring
    simp only [clusterRel, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    change 1 * S 0 + (-(q : ℤ) * S (0 : Fin (d + 2)).succ +
      ((q : ℤ) - 1) * S (Fin.last (d + 2))) = 0
    rw [hS0, hS1, hSl]; ring
  refine isOrderModel_iff_int.mpr ⟨strictMono_clusterFamily hq hθ_sm hθ_bd, hS_sm,
    fun γ hbal hmass ↦ ⟨fun hdotR ↦ ?_, fun hdotI ↦ ?_⟩⟩
  · rcases (zeroProfile_clusterFamily (by omega) hθ_li γ).mp ⟨hbal, hmass, hdotR⟩ with
        rfl | rfl | rfl
    · simp
    · exact hdot_rel
    · rw [dotInt_neg_right, hdot_rel, neg_zero]
  · have pos_zero_case : ∀ ν : Fin (d + 3) → ℤ, IsBalanced ν → balancedMass ν ≤ q →
        dotInt S ν = 0 → 1 ≤ ν 0 → ν = clusterRel d q := fun ν hνb hνm hνd hz1 ↦ by
      set p : ℕ := balancedMass ν
      set z : ℕ := (ν 0).toNat
      have hz_cast : (z : ℤ) = ν 0 := Int.toNat_of_nonneg (by omega)
      have hz_pos : 1 ≤ z := by omega
      let P_sum : ℤ := ∑ x : Fin (d + 2), ((ν x.succ).toNat : ℤ)
      let N_sum : ℤ := ∑ x : Fin (d + 2), ((-ν x.succ).toNat : ℤ)
      have hP_eq : (z : ℤ) + P_sum = (p : ℤ) := by
        have hm := balancedMass_def ν
        rw [Fin.sum_univ_succ] at hm
        have hmZ : ((ν 0).toNat : ℤ) + ∑ i : Fin (d + 2), ((ν i.succ).toNat : ℤ) =
            (balancedMass ν : ℤ) := by exact_mod_cast hm.symm
        exact hmZ
      have hN_eq : N_sum = (p : ℤ) := by
        have hm := hνb.balancedMass_neg_eq.symm.trans (balancedMass_def (-ν))
        rw [Fin.sum_univ_succ] at hm
        have h0_neg : (-ν 0).toNat = 0 := by omega
        simp only [Pi.neg_apply, h0_neg, zero_add] at hm
        have hmZ : ∑ x : Fin (d + 2), ((-ν x.succ).toNat : ℤ) = (balancedMass ν : ℤ) := by
          exact_mod_cast hm.symm
        exact hmZ
      have hPN_dot : ∑ x : Fin (d + 2), ((ν x.succ).toNat : ℤ) * S x.succ =
          ∑ x : Fin (d + 2), ((-ν x.succ).toNat : ℤ) * S x.succ := by
        rw [dotInt_def, Fin.sum_univ_succ] at hνd
        have hS0 : S 0 = 0 := rfl
        rw [hS0, mul_zero, zero_add] at hνd
        have hdecomp : ∀ x : Fin (d + 2),
            ν x.succ * S x.succ =
              ((ν x.succ).toNat : ℤ) * S x.succ - ((-ν x.succ).toNat : ℤ) * S x.succ :=
          fun x ↦ by
            have hx : ν x.succ = ((ν x.succ).toNat : ℤ) - ((-ν x.succ).toNat : ℤ) := by omega
            have hsub := sub_mul ((ν x.succ).toNat : ℤ) ((-ν x.succ).toNat : ℤ) (S x.succ)
            rw [← hx] at hsub; exact hsub
        rw [Finset.sum_congr rfl (fun x _ ↦ hdecomp x), Finset.sum_sub_distrib, sub_eq_zero] at hνd
        exact hνd
      have hS_lo : ∀ x : Fin (d + 2), ((q : ℤ) - 1) * c ≤ S x.succ := fun x ↦ by
        change ((q : ℤ) - 1) * c ≤ ((q : ℤ) - 1) * c + S_core x
        have : 0 ≤ S_core x := hSc0 ▸ hSc_sm.monotone (Fin.zero_le x)
        omega
      have hS_hi : ∀ x : Fin (d + 2), S x.succ ≤ (q : ℤ) * c := fun x ↦ by
        change ((q : ℤ) - 1) * c + S_core x ≤ (q : ℤ) * c
        have : S_core x ≤ c := hSc_sm.monotone (Fin.le_last x)
        linarith
      have hup : ∑ x : Fin (d + 2), ((ν x.succ).toNat : ℤ) * S x.succ ≤
          ((p : ℤ) - (z : ℤ)) * ((q : ℤ) * c) := by
        calc ∑ x : Fin (d + 2), ((ν x.succ).toNat : ℤ) * S x.succ
            ≤ ∑ x : Fin (d + 2), ((ν x.succ).toNat : ℤ) * ((q : ℤ) * c) :=
              Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hS_hi x) (by positivity)
          _ = P_sum * ((q : ℤ) * c) := (Finset.sum_mul _ _ _).symm
          _ = ((p : ℤ) - (z : ℤ)) * ((q : ℤ) * c) := by rw [show P_sum = (p : ℤ) - (z : ℤ) by omega]
      have hlo : (p : ℤ) * (((q : ℤ) - 1) * c) ≤
          ∑ x : Fin (d + 2), ((-ν x.succ).toNat : ℤ) * S x.succ := by
        calc (p : ℤ) * (((q : ℤ) - 1) * c)
            = N_sum * (((q : ℤ) - 1) * c) := by rw [hN_eq]
          _ = ∑ x : Fin (d + 2), ((-ν x.succ).toNat : ℤ) * (((q : ℤ) - 1) * c) :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ x : Fin (d + 2), ((-ν x.succ).toNat : ℤ) * S x.succ :=
              Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hS_lo x) (by positivity)
      have hzq_le_p : z * q ≤ p := by
        have hineq : c * (((z : ℤ) * (q : ℤ)) - (p : ℤ)) ≤ 0 := by nlinarith [hPN_dot, hup, hlo]
        have : (z : ℤ) * (q : ℤ) ≤ (p : ℤ) := by nlinarith
        exact_mod_cast this
      have hp_le_q : p ≤ q := hνm
      have hz_eq_1 : z = 1 := by nlinarith
      have hp_eq_q : p = q := by nlinarith
      have hup_eq : ∑ x : Fin (d + 2), ((ν x.succ).toNat : ℤ) * S x.succ =
          ∑ x : Fin (d + 2), ((ν x.succ).toNat : ℤ) * ((q : ℤ) * c) := by
        apply le_antisymm
        · exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hS_hi x) (by positivity)
        · rw [← Finset.sum_mul]
          change P_sum * ((q : ℤ) * c) ≤ _
          rw [show P_sum = (p : ℤ) - (z : ℤ) by omega, hz_eq_1, hp_eq_q, hPN_dot]
          simpa [hp_eq_q, mul_comm, mul_left_comm, mul_assoc] using hlo
      have hlo_eq : ∑ x : Fin (d + 2), ((-ν x.succ).toNat : ℤ) * (((q : ℤ) - 1) * c) =
          ∑ x : Fin (d + 2), ((-ν x.succ).toNat : ℤ) * S x.succ := by
        apply le_antisymm
        · exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hS_lo x) (by positivity)
        · rw [← Finset.sum_mul]
          change _ ≤ N_sum * (((q : ℤ) - 1) * c)
          rw [hN_eq, hp_eq_q, ← hPN_dot]
          simpa [hz_eq_1, hp_eq_q, mul_comm, mul_left_comm, mul_assoc] using hup
      have hP_term := (Finset.sum_eq_sum_iff_of_le (fun x _ ↦
        mul_le_mul_of_nonneg_left (hS_hi x) (by positivity))).mp hup_eq
      have hN_term := (Finset.sum_eq_sum_iff_of_le (fun x _ ↦
        mul_le_mul_of_nonneg_left (hS_lo x) (by positivity))).mp hlo_eq
      have hP_zero : ∀ x : Fin (d + 2), x ≠ Fin.last (d + 1) → (ν x.succ).toNat = 0 :=
        fun x hx ↦ by
          have hlt : S x.succ < (q : ℤ) * c := by
            change ((q : ℤ) - 1) * c + S_core x < (q : ℤ) * c
            have : S_core x < c := hSc_sm (lt_of_le_of_ne (Fin.le_last x) hx)
            linarith
          have heq := hP_term x (Finset.mem_univ x)
          have : ((ν x.succ).toNat : ℤ) = 0 := by nlinarith
          exact_mod_cast this
      have hN_zero : ∀ x : Fin (d + 2), x ≠ 0 → (-ν x.succ).toNat = 0 := fun x hx ↦ by
        have hgt : ((q : ℤ) - 1) * c < S x.succ := by
          change ((q : ℤ) - 1) * c < ((q : ℤ) - 1) * c + S_core x
          have : 0 < S_core x := hSc0 ▸ hSc_sm (Fin.pos_iff_ne_zero.mpr hx)
          linarith
        have heq := hN_term x (Finset.mem_univ x)
        have : ((-ν x.succ).toNat : ℤ) = 0 := by nlinarith
        exact_mod_cast this
      have h0_ne_last : (0 : Fin (d + 2)) ≠ Fin.last (d + 1) := by
        intro h; have := congrArg Fin.val h; simp at this
      have hν0 : ν 0 = 1 := by rw [← hz_cast, hz_eq_1]; rfl
      have hν1 : ν (0 : Fin (d + 2)).succ = -(q : ℤ) := by
        have hp1 : (ν (0 : Fin (d + 2)).succ).toNat = 0 := hP_zero 0 h0_ne_last
        have hn_sum := hN_eq
        dsimp [N_sum] at hn_sum
        rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [hN_zero x hx]) (by simp),
          hp_eq_q] at hn_sum
        omega
      have hν_last : ν (Fin.last (d + 2)) = (q : ℤ) - 1 := by
        have hn_l : (-ν (Fin.last (d + 1)).succ).toNat = 0 :=
          hN_zero (Fin.last (d + 1)) h0_ne_last.symm
        have hp_sum : P_sum = (q : ℤ) - 1 := by omega
        dsimp [P_sum] at hp_sum
        rw [Finset.sum_eq_single (Fin.last (d + 1))
          (fun x _ hx ↦ by simp [hP_zero x hx]) (by simp)] at hp_sum
        change ν (Fin.last (d + 1)).succ = (q : ℤ) - 1
        omega
      ext y
      refine Fin.cases (by simp [clusterRel, hν0]) (fun x ↦ ?_) y
      refine Fin.cases (by rw [hν1]; simp [clusterRel]) (fun w ↦ ?_) x
      refine Fin.lastCases ?_ (fun i ↦ ?_) w
      · change ν (Fin.last (d + 2)) = (Fin.snoc 0 ((q : ℤ) - 1) : Fin (d + 1) → ℤ) (Fin.last d)
        rw [hν_last, Fin.snoc_last]
      · change ν i.castSucc.succ.succ =
          (Fin.snoc 0 ((q : ℤ) - 1) : Fin (d + 1) → ℤ) i.castSucc
        have hp_i : (ν i.castSucc.succ.succ).toNat = 0 :=
          hP_zero i.castSucc.succ (by
            intro h; have := congrArg Fin.val h; simp at this; omega)
        have hn_i : (-ν i.castSucc.succ.succ).toNat = 0 :=
          hN_zero i.castSucc.succ (Fin.succ_ne_zero _)
        have hzero : ν i.castSucc.succ.succ = 0 := by omega
        rw [hzero, Fin.snoc_castSucc]; rfl
    rcases lt_trichotomy (γ 0) 0 with hneg | h0 | hpos
    · have hceq := pos_zero_case (-γ) hbal.neg (by rwa [hbal.balancedMass_neg_eq])
        (by rw [dotInt_neg_right, hdotI, neg_zero]) (by simp; omega)
      have hγ_neg : γ = -clusterRel d q := by ext y; simpa using congrArg Neg.neg (congrFun hceq y)
      rw [hγ_neg, dotReal_neg_right, dotReal_clusterFamily_clusterRel, neg_zero]
    · let η : Fin (d + 2) → ℤ := fun x ↦ γ x.succ
      have hη_bal : IsBalanced η := (isBalanced_iff _).mpr (by
        have hs := (isBalanced_iff γ).mp hbal
        rw [Fin.sum_univ_succ, h0, zero_add] at hs; exact hs)
      have hη_mass : balancedMass η ≤ q := by
        have hm : balancedMass η = balancedMass γ := by
          rw [balancedMass_def, balancedMass_def,
            Fin.sum_univ_succ (f := fun y ↦ (γ y).toNat), h0]; simp [η]
        exact hm.le.trans hmass
      have hη_dot : dotInt S_core η = 0 := by
        rw [dotInt_def, Fin.sum_univ_succ, h0, zero_mul, zero_add] at hdotI
        have hsplit : ∑ x : Fin (d + 2), γ x.succ * S x.succ =
            (∑ x : Fin (d + 2), η x) * (((q : ℤ) - 1) * c) + dotInt S_core η := by
          rw [dotInt_def, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by
            change η x * (((q : ℤ) - 1) * c + S_core x) = _; ring
        rw [hsplit, (isBalanced_iff η).mp hη_bal, zero_mul, zero_add] at hdotI
        exact hdotI
      have hη0 : η = 0 := hSc.2 η hη_bal hη_mass hη_dot
      have hγ0 : γ = 0 := by
        ext y; exact Fin.cases h0 (fun x ↦ congrFun hη0 x) y
      rw [hγ0]; simp
    · rw [pos_zero_case γ hbal hmass hdotI hpos]
      exact dotReal_clusterFamily_clusterRel q θ

private lemma isPrimitiveAlphabet_clusterModel {d : ℕ} (q : ℕ) {S_core : Fin (d + 2) → ℤ}
    (hSc_prim : IsPrimitiveAlphabet S_core) :
    IsPrimitiveAlphabet (clusterModel q S_core) := by
  have hSc0 : S_core 0 = 0 := (isPrimitiveAlphabet_iff S_core).mp hSc_prim |>.1
  have hSc_gcd : (Finset.univ.gcd fun x : Fin (d + 2) ↦ (S_core x).natAbs) = 1 :=
    (isPrimitiveAlphabet_iff S_core).mp hSc_prim |>.2
  rw [isPrimitiveAlphabet_iff]
  refine ⟨rfl, Nat.dvd_one.mp ?_⟩
  rw [← hSc_gcd]
  set g := Finset.univ.gcd fun y : Fin (d + 3) ↦ (clusterModel q S_core y).natAbs
  have hdvd_S : ∀ y : Fin (d + 3), (g : ℤ) ∣ clusterModel q S_core y := fun y ↦
    Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ y))
  have hdvd_1 : (g : ℤ) ∣ ((q : ℤ) - 1) * S_core (Fin.last (d + 1)) := by
    simpa [clusterModel, hSc0] using hdvd_S 1
  refine Finset.dvd_gcd fun x _ ↦ Int.ofNat_dvd_left.mp ?_
  have hx : S_core x =
      clusterModel q S_core x.succ - ((q : ℤ) - 1) * S_core (Fin.last (d + 1)) := by
    simp [clusterModel]
  rw [hx]; exact dvd_sub (hdvd_S x.succ) hdvd_1

/-- **Theorem (`M-thm:cluster-k`, lines 1447–1479)**: for `d : ℕ` (`k = d + 2 ≥ 2`), `2 ≤ q`, and
`0 < θ_0 < ⋯ < θ_{d-1} < 1` with `(1, θ_0, …, θ_{d-1})` `ℚ`-linearly independent, the
`(d + 3)`-letter cluster alphabet `clusterFamily q θ` has `shortRelRank = 1` (with sole primitive
short relation `clusterRel d q` up to sign),
`minModelDiam q (clusterFamily q θ) = q * minRelFreeDiam (d + 2) q`, and `clusterModel q S_core` is
a primitive `q`-model of diameter `q * alphabetDiam S_core` for every primitive `q`-relation-free
`(d + 2)`-alphabet `S_core`. -/
theorem cluster_family_exact {d q : ℕ} (hq : 2 ≤ q)
    {θ : Fin d → ℝ} (hθ_sm : StrictMono θ) (hθ_bd : ∀ i : Fin d, 0 < θ i ∧ θ i < 1)
    (hθ_li : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) :
    StrictMono (clusterFamily q θ) ∧
    shortRelRank q (clusterFamily q θ) = 1 ∧
    alphabetGcd (clusterRel d q) = 1 ∧
    (∀ γ, γ ∈ zeroProfile q (clusterFamily q θ) ↔
      γ = 0 ∨ γ = clusterRel d q ∨ γ = -clusterRel d q) ∧
    (∀ S_core : Fin (d + 2) → ℤ, IsPrimitiveAlphabet S_core → HasNoShortRelInt q S_core →
      IsPrimitiveAlphabet (clusterModel q S_core) ∧
      IsOrderModel q (clusterFamily q θ) (clusterModel q S_core) ∧
      alphabetDiam (clusterModel q S_core) = q * alphabetDiam S_core) ∧
    minModelDiam q (clusterFamily q θ) = q * minRelFreeDiam (d + 2) q := by
  have hsm_fam := strictMono_clusterFamily hq hθ_sm hθ_bd
  have hmod_prop : ∀ S_core : Fin (d + 2) → ℤ,
      IsPrimitiveAlphabet S_core → HasNoShortRelInt q S_core →
        IsPrimitiveAlphabet (clusterModel q S_core) ∧
        IsOrderModel q (clusterFamily q θ) (clusterModel q S_core) ∧
        alphabetDiam (clusterModel q S_core) = q * alphabetDiam S_core := by
    intro S_core hprim hno
    have hSc0 : S_core 0 = 0 := (isPrimitiveAlphabet_iff S_core).mp hprim |>.1
    have hmod := isOrderModel_clusterModel hq hθ_sm hθ_bd hθ_li hSc0 hno
    have hc_nn : 0 ≤ S_core (Fin.last (d + 1)) := hSc0 ▸ hno.1.monotone (Fin.zero_le _)
    have hdiam : alphabetDiam (clusterModel q S_core) = q * alphabetDiam S_core := by
      rw [alphabetDiam_succ, alphabetDiam_succ, hSc0, sub_zero]
      have hl : clusterModel q S_core (Fin.last (d + 2)) = (q : ℤ) * S_core (Fin.last (d + 1)) := by
        change ((q : ℤ) - 1) * S_core (Fin.last (d + 1)) + S_core (Fin.last (d + 1)) = _
        ring
      have h0 : clusterModel q S_core 0 = 0 := rfl
      rw [hl, h0, sub_zero, Int.toNat_mul (by omega) hc_nn, Int.toNat_natCast]
    exact ⟨isPrimitiveAlphabet_clusterModel q hprim, hmod, hdiam⟩
  refine ⟨hsm_fam, shortRelRank_clusterFamily (by omega) hθ_li, alphabetGcd_clusterRel d q,
    zeroProfile_clusterFamily (by omega) hθ_li, hmod_prop, ?_⟩
  have hno_core := hasNoShortRel_clusterCoreReal q hθ_sm hθ_bd hθ_li
  obtain ⟨S_min, hS_min_mod, hS_min_prim, hS_min_diam⟩ :=
    exists_primitive_isOrderModel_alphabetDiam_eq_minModelDiam (by omega : 2 ≤ d + 2)
      (exists_isOrderModel q hno_core.1)
  have hS_min_no : HasNoShortRelInt q S_min := hno_core.isOrderModel_iff.mp hS_min_mod
  have hS_min_L : alphabetDiam S_min = minRelFreeDiam (d + 2) q :=
    hS_min_diam.trans hno_core.minModelDiam_eq_minRelFreeDiam
  obtain ⟨_, hmod_upper, hdiam_upper⟩ := hmod_prop S_min hS_min_prim hS_min_no
  refine le_antisymm ((minModelDiam_le hmod_upper).trans_eq (hdiam_upper.trans (by rw [hS_min_L])))
    (le_minModelDiam ⟨_, hmod_upper⟩ fun S hS ↦ ?_)
  let S' : Fin (d + 3) → ℤ := fun y ↦ S y + (-S 0)
  have hS'_mod : IsOrderModel q (clusterFamily q θ) S' := isOrderModel_add_const (-S 0) hS
  have hS'_sm : StrictMono S' := hS'_mod.strictMono_int
  have hS'0 : S' 0 = 0 := by simp [S']
  have hS'_diam : alphabetDiam S' = alphabetDiam S := alphabetDiam_add_const S (-S 0)
  have hrel_mem : clusterRel d q ∈ zeroProfile q (clusterFamily q θ) :=
    (zeroProfile_clusterFamily (by omega) hθ_li _).mpr (Or.inr (Or.inl rfl))
  have hdot_S' : dotInt S' (clusterRel d q) = 0 :=
    ((isOrderModel_iff_int.mp hS'_mod).2.2 _ hrel_mem.1 hrel_mem.2.1).mp hrel_mem.2.2
  rw [dotInt_def, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hdot_S'
  simp only [clusterRel, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hdot_S'
  change 1 * S' 0 + (-(q : ℤ) * S' (0 : Fin (d + 2)).succ +
    ((q : ℤ) - 1) * S' (Fin.last (d + 2))) = 0 at hdot_S'
  rw [hS'0, mul_zero, zero_add] at hdot_S'
  have hSl_pos : 0 < S' (Fin.last (d + 2)) := hS'0 ▸ hS'_sm (Fin.pos_iff_ne_zero.mpr (by
    intro h; have := congrArg Fin.val h; simp at this))
  have hcop : Nat.Coprime q (q - 1) := by
    rw [show q = (q - 1) + 1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hq_dvd_nat : q ∣ (S' (Fin.last (d + 2))).natAbs := by
    refine hcop.dvd_of_dvd_mul_left ?_
    have hdvdZ : (q : ℤ) ∣ ((q : ℤ) - 1) * S' (Fin.last (d + 2)) :=
      ⟨S' (0 : Fin (d + 2)).succ, by linarith⟩
    have hq1_eq : ((q : ℤ) - 1).natAbs = q - 1 := by omega
    rw [← hq1_eq, ← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp hdvdZ
  obtain ⟨u, hu⟩ : (q : ℤ) ∣ S' (Fin.last (d + 2)) := Int.ofNat_dvd_left.mpr hq_dvd_nat
  have hu_pos : 0 < u := by nlinarith
  have hS'1 : S' (0 : Fin (d + 2)).succ = ((q : ℤ) - 1) * u := by
    apply mul_left_cancel₀ (show (q : ℤ) ≠ 0 by omega)
    calc (q : ℤ) * S' (0 : Fin (d + 2)).succ
        = ((q : ℤ) - 1) * S' (Fin.last (d + 2)) := by linarith
      _ = (q : ℤ) * (((q : ℤ) - 1) * u) := by rw [hu]; ring
  let Sc : Fin (d + 2) → ℤ := fun x ↦ S' x.succ - ((q : ℤ) - 1) * u
  have hSc_sm : StrictMono Sc := fun x₁ x₂ hx ↦
    sub_lt_sub_right (hS'_sm (Fin.succ_lt_succ_iff.mpr hx)) _
  have hSc_no : HasNoShortRelInt q Sc := by
    refine ⟨hSc_sm, fun η hηb hηm hηd ↦ ?_⟩
    let γ : Fin (d + 3) → ℤ := Fin.cons 0 η
    have hγb : IsBalanced γ := (isBalanced_iff _).mpr (by
      rw [Fin.sum_univ_succ]; simp [γ, (isBalanced_iff η).mp hηb])
    have hγm : balancedMass γ ≤ q := by
      have hm : balancedMass γ = balancedMass η := by
        rw [balancedMass_def, balancedMass_def,
          Fin.sum_univ_succ (f := fun y ↦ (γ y).toNat)]; simp [γ]
      exact hm.le.trans hηm
    have hγd : dotInt S' γ = 0 := by
      rw [dotInt_def, Fin.sum_univ_succ]
      simp only [γ, Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ]
      have hconv : ∑ x : Fin (d + 2), η x * S' x.succ =
          dotInt Sc η + (∑ x : Fin (d + 2), η x) * (((q : ℤ) - 1) * u) := by
        rw [dotInt_def, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by dsimp [Sc]; ring
      rw [hconv, hηd, (isBalanced_iff η).mp hηb, zero_mul, add_zero]
    have hγR : dotReal (clusterFamily q θ) γ = 0 :=
      ((isOrderModel_iff_int.mp hS'_mod).2.2 γ hγb hγm).mpr hγd
    have hγ_eq := eq_zsmul_clusterRel_of_dotReal_eq_zero hθ_li hγb hγR
    have hγ0 : γ 0 = 0 := rfl
    rw [hγ0, zero_smul] at hγ_eq
    ext x; exact congrFun hγ_eq x.succ
  have hSc_diam : alphabetDiam Sc = u.toNat := by
    rw [alphabetDiam_succ]
    have hSc0_eq : Sc 0 = 0 := by change S' (0 : Fin (d + 2)).succ - ((q : ℤ) - 1) * u = 0; linarith
    have hScl_eq : Sc (Fin.last (d + 1)) = u := by
      change S' (Fin.last (d + 2)) - ((q : ℤ) - 1) * u = u; rw [hu]; ring
    rw [hSc0_eq, hScl_eq, sub_zero]
  have hS'_diam_eq : alphabetDiam S' = q * u.toNat := by
    rw [alphabetDiam_succ, hS'0, sub_zero, hu,
      Int.toNat_mul (by omega) hu_pos.le, Int.toNat_natCast]
  rw [← hS'_diam, hS'_diam_eq]
  exact Nat.mul_le_mul_left q ((minRelFreeDiam_le hSc_no).trans_eq hSc_diam)

/-- **Main Theorem G / Five-letter cluster corollary (`M-thmG`, `M-thm:cluster-model`, lines
166–169, 1483–1507)**: for `2 ≤ q` and `0 < θ < η < 1` with `(1, θ, η)` `ℚ`-linearly independent,
`![0, q - 1, q - 1 + θ, q - 1 + η, q]` has exact minimum `q`-model diameter
`q * minRelFreeDiam 4 q` (attained at `q = 2` by `![0, 6, 7, 10, 12]` of diameter `12` and at
`q = 3` by `![0, 22, 23, 29, 33]` of diameter `33`), with binomial lower bound
`Nat.choose (q + 3) 3 - 1 ≤ q * minRelFreeDiam 4 q`. -/
theorem cluster_five_exact {q : ℕ} (hq : 2 ≤ q) {θ η : ℝ}
    (hθ0 : 0 < θ) (hθη : θ < η) (hη1 : η < 1) (hli : LinearIndependent ℚ ![1, θ, η]) :
    minModelDiam q ![0, (q : ℝ) - 1, (q : ℝ) - 1 + θ, (q : ℝ) - 1 + η, (q : ℝ)] =
      q * minRelFreeDiam 4 q ∧
    Nat.choose (q + 3) 3 - 1 ≤ q * minRelFreeDiam 4 q ∧
    q ^ 2 + 6 * q + 11 ≤ 6 * minRelFreeDiam 4 q ∧
    (clusterModel 2 (rankZeroFourModel 2) = ![0, 6, 7, 10, 12] ∧
      IsPrimitiveAlphabet ![0, 6, 7, 10, 12] ∧
      IsOrderModel 2 ![0, 1, 1 + θ, 1 + η, 2] ![0, 6, 7, 10, 12] ∧
      alphabetDiam ![0, 6, 7, 10, 12] = 12) ∧
    (clusterModel 3 (rankZeroFourModel 3) = ![0, 22, 23, 29, 33] ∧
      IsPrimitiveAlphabet ![0, 22, 23, 29, 33] ∧
      IsOrderModel 3 ![0, 2, 2 + θ, 2 + η, 3] ![0, 22, 23, 29, 33] ∧
      alphabetDiam ![0, 22, 23, 29, 33] = 33) := by
  let θ_vec : Fin 2 → ℝ := ![θ, η]
  have hsm_v : StrictMono θ_vec := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [θ_vec]
  have hbd_v : ∀ i : Fin 2, 0 < θ_vec i ∧ θ_vec i < 1 := fun i ↦ by
    fin_cases i <;> dsimp [θ_vec] <;> constructor <;> linarith
  have hcons_eq : Fin.cons (1 : ℝ) θ_vec = ![1, θ, η] := by
    ext i; fin_cases i <;> rfl
  have hli_v : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ_vec) := hcons_eq ▸ hli
  have hfam_eq : ∀ q' : ℕ, clusterFamily q' θ_vec =
      ![0, (q' : ℝ) - 1, (q' : ℝ) - 1 + θ, (q' : ℝ) - 1 + η, (q' : ℝ)] := fun q' ↦ by
    have hcore_eq : clusterCoreReal θ_vec = ![0, θ, η, 1] := by
      ext j; fin_cases j <;> simp [clusterCoreReal, θ_vec]
    ext i; fin_cases i
    · rfl
    · change (q' : ℝ) - 1 + clusterCoreReal θ_vec 0 = (q' : ℝ) - 1; rw [hcore_eq]; simp
    · change (q' : ℝ) - 1 + clusterCoreReal θ_vec 1 = (q' : ℝ) - 1 + θ; rw [hcore_eq]; simp
    · change (q' : ℝ) - 1 + clusterCoreReal θ_vec 2 = (q' : ℝ) - 1 + η; rw [hcore_eq]; simp
    · change (q' : ℝ) - 1 + clusterCoreReal θ_vec 3 = (q' : ℝ); rw [hcore_eq]; simp
  have hmain := cluster_family_exact hq hsm_v hbd_v hli_v
  have hmin_eq : minModelDiam q ![0, (q : ℝ) - 1, (q : ℝ) - 1 + θ, (q : ℝ) - 1 + η, (q : ℝ)] =
      q * minRelFreeDiam 4 q := by rw [← hfam_eq q]; exact hmain.2.2.2.2.2
  have hchoose2 : ∀ n : ℕ, 2 * Nat.choose (n + 2) 2 = (n + 2) * (n + 1) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
      linarith
  have hchoose3 : ∀ n : ℕ, 6 * Nat.choose (n + 3) 3 = (n + 3) * (n + 2) * (n + 1) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.choose_succ_succ, Nat.mul_add]
      have h2 := hchoose2 (n + 1)
      rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at h2
      nlinarith
  have h6L4 : q ^ 2 + 6 * q + 11 ≤ 6 * minRelFreeDiam 4 q := by
    rw [minRelFreeDiam_four_eq hq]
    by_cases hp : q % 2 = 1
    · obtain ⟨t, ht⟩ : 2 ∣ (q + 1) * (q + 2) := dvd_mul_of_dvd_left (by omega) _
      simp only [hp, ↓reduceIte]
      rw [ht, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      nlinarith
    · obtain ⟨t, ht⟩ : 2 ∣ (q + 1) * (q + 2) := dvd_mul_of_dvd_right (by omega) _
      simp only [hp, ↓reduceIte, add_zero]
      rw [ht, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      nlinarith
  have hbinom : Nat.choose (q + 3) 3 - 1 ≤ q * minRelFreeDiam 4 q := by
    have hc := hchoose3 q
    have hmul : 6 * Nat.choose (q + 3) 3 ≤ 6 * (q * minRelFreeDiam 4 q) + 6 := by nlinarith
    omega
  obtain ⟨h4_2, h4_3, _, _, _, _, _⟩ := rankZeroFourModel_table
  have hm2 : clusterModel 2 (rankZeroFourModel 2) = ![0, 6, 7, 10, 12] := by
    rw [h4_2]; ext i; fin_cases i <;> decide
  have hm3 : clusterModel 3 (rankZeroFourModel 3) = ![0, 22, 23, 29, 33] := by
    rw [h4_3]; ext i; fin_cases i <;> decide
  have hc2 := (cluster_family_exact (q := 2) (by decide) hsm_v hbd_v
    hli_v).2.2.2.2.1 (rankZeroFourModel 2) (isPrimitiveAlphabet_rankZeroFourModel 2)
      (hasNoShortRelInt_rankZeroFourModel (by decide))
  have hc3 := (cluster_family_exact (q := 3) (by decide) hsm_v hbd_v
    hli_v).2.2.2.2.1 (rankZeroFourModel 3) (isPrimitiveAlphabet_rankZeroFourModel 3)
      (hasNoShortRelInt_rankZeroFourModel (by decide))
  have hf2 : clusterFamily 2 θ_vec = ![0, 1, 1 + θ, 1 + η, 2] := by
    rw [hfam_eq 2]; norm_num
  have hf3 : clusterFamily 3 θ_vec = ![0, 2, 2 + θ, 2 + η, 3] := by
    rw [hfam_eq 3]; norm_num
  exact ⟨hmin_eq, hbinom, h6L4,
    ⟨hm2, hm2 ▸ hc2.1, hf2 ▸ hm2 ▸ hc2.2.1, by decide⟩,
    ⟨hm3, hm3 ▸ hc3.1, hf3 ▸ hm3 ▸ hc3.2.1, by decide⟩⟩

/-- Alias `theorem_G` matching label `M-thmG` (`lines 166–169`). -/
theorem theorem_G {q : ℕ} (hq : 2 ≤ q) {θ η : ℝ}
    (hθ0 : 0 < θ) (hθη : θ < η) (hη1 : η < 1) (hli : LinearIndependent ℚ ![1, θ, η]) :
    minModelDiam q ![0, (q : ℝ) - 1, (q : ℝ) - 1 + θ, (q : ℝ) - 1 + η, (q : ℝ)] =
      q * minRelFreeDiam 4 q :=
  (cluster_five_exact hq hθ0 hθη hη1 hli).1

end ClusterFamilies

section AppendQMax

/-- Append `q * T (Fin.last n)` to a real alphabet `T : Fin (n + 1) → ℝ` (`M-lem:append-qmax`). -/
def appendQMax (q : ℕ) {n : ℕ} (T : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.snoc T ((q : ℝ) * T (Fin.last n))

/-- Definitional unfolding of `appendQMax`. -/
theorem appendQMax_def (q : ℕ) {n : ℕ} (T : Fin (n + 1) → ℝ) :
    appendQMax q T = Fin.snoc T ((q : ℝ) * T (Fin.last n)) := rfl

@[simp] theorem appendQMax_zero (q : ℕ) {n : ℕ} (T : Fin (n + 1) → ℝ) :
    appendQMax q T 0 = T 0 := by
  change (Fin.snoc T ((q : ℝ) * T (Fin.last n)) : Fin (n + 2) → ℝ) (0 : Fin (n + 1)).castSucc = T 0
  exact Fin.snoc_castSucc _ _ _

/-- Append `q * S (Fin.last n)` to an integer alphabet `S : Fin (n + 1) → ℤ`. -/
def appendQMaxInt (q : ℕ) {n : ℕ} (S : Fin (n + 1) → ℤ) : Fin (n + 2) → ℤ :=
  Fin.snoc S ((q : ℤ) * S (Fin.last n))

/-- Definitional unfolding of `appendQMaxInt`. -/
theorem appendQMaxInt_def (q : ℕ) {n : ℕ} (S : Fin (n + 1) → ℤ) :
    appendQMaxInt q S = Fin.snoc S ((q : ℤ) * S (Fin.last n)) := rfl

/-- The new primitive `q`-relation `(q - 1) e_0 - q e_n + e_{n+1}` of `appendQMax q T`. -/
def appendQMaxRel (n q : ℕ) : Fin (n + 2) → ℤ :=
  Pi.single 0 ((q : ℤ) - 1) - Pi.single (Fin.last n).castSucc (q : ℤ) +
    Pi.single (Fin.last (n + 1)) 1

/-- Definitional unfolding of `appendQMaxRel`. -/
theorem appendQMaxRel_def (n q : ℕ) :
    appendQMaxRel n q =
      Pi.single 0 ((q : ℤ) - 1) - Pi.single (Fin.last n).castSucc (q : ℤ) +
        Pi.single (Fin.last (n + 1)) 1 := rfl

private lemma appendQMaxRel_apply_zero {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    appendQMaxRel n q 0 = (q : ℤ) - 1 := by
  have h1 : (0 : Fin (n + 2)) ≠ (Fin.last n).castSucc := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have h2 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp [appendQMaxRel, h1, h2]

private lemma appendQMaxRel_apply_penult {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    appendQMaxRel n q (Fin.last n).castSucc = -(q : ℤ) := by
  have h1 : (Fin.last n).castSucc ≠ (0 : Fin (n + 2)) := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have h2 : (Fin.last n).castSucc ≠ Fin.last (n + 1) := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp [appendQMaxRel, h1, h2]

private lemma appendQMaxRel_apply_last (n q : ℕ) :
    appendQMaxRel n q (Fin.last (n + 1)) = 1 := by
  have h1 : Fin.last (n + 1) ≠ (0 : Fin (n + 2)) := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  have h2 : Fin.last (n + 1) ≠ (Fin.last n).castSucc := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp [appendQMaxRel, h1, h2]

private lemma appendQMaxRel_apply_other {n : ℕ} (q : ℕ) {y : Fin (n + 2)}
    (hy0 : y ≠ 0) (hyp : y ≠ (Fin.last n).castSucc) (hyl : y ≠ Fin.last (n + 1)) :
    appendQMaxRel n q y = 0 := by
  simp [appendQMaxRel, hy0, hyp, hyl]

private lemma isBalanced_appendQMaxRel (n q : ℕ) : IsBalanced (appendQMaxRel n q) := by
  rw [isBalanced_iff, appendQMaxRel_def]
  have hs : ∀ (y : Fin (n + 2)) (c : ℤ),
      ∑ x : Fin (n + 2), (Pi.single y c : Fin (n + 2) → ℤ) x = c := fun y c ↦ by
    rw [Finset.sum_eq_single y (fun x _ hx ↦ by simp [hx]) (by simp)]; simp
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs]
  ring

private lemma balancedMass_appendQMaxRel {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    balancedMass (appendQMaxRel n q) = q := by
  rw [balancedMass_def, Fin.sum_univ_castSucc, appendQMaxRel_apply_last]
  have hterm : ∀ x : Fin (n + 1), (appendQMaxRel n q x.castSucc).toNat =
      if x = 0 then q - 1 else 0 := fun x ↦ by
    by_cases hx0 : x = 0
    · subst hx0; simp [appendQMaxRel_apply_zero hn q]
    · by_cases hxl : x = Fin.last n
      · subst hxl; simp [hx0, appendQMaxRel_apply_penult hn q]
      · have hne0 : x.castSucc ≠ 0 := fun h ↦ hx0 (Fin.ext (by simpa using congrArg Fin.val h))
        have hnep : x.castSucc ≠ (Fin.last n).castSucc := fun h ↦ hxl (Fin.castSucc_inj.mp h)
        have hnel : x.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last x
        rw [appendQMaxRel_apply_other q hne0 hnep hnel]; simp [hx0]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_ite_eq']
  simp; omega

private lemma alphabetGcd_appendQMaxRel (n q : ℕ) : alphabetGcd (appendQMaxRel n q) = 1 := by
  rw [alphabetGcd_def]
  exact Nat.dvd_one.mp (by
    simpa [appendQMaxRel_apply_last] using Finset.gcd_dvd
      (f := fun y : Fin (n + 2) ↦ (appendQMaxRel n q y).natAbs)
      (Finset.mem_univ (Fin.last (n + 1))))

private lemma dotReal_appendQMax_appendQMaxRel {n q : ℕ} {U : Fin (n + 1) → ℝ} (hU0 : U 0 = 0) :
    dotReal (appendQMax q U) (appendQMaxRel n q) = 0 := by
  rw [dotReal_def, appendQMaxRel_def]
  simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs : ∀ (y : Fin (n + 2)) (c : ℤ),
      ∑ x : Fin (n + 2), ((Pi.single y c : Fin (n + 2) → ℤ) x : ℝ) * appendQMax q U x =
        (c : ℝ) * appendQMax q U y := fun y c ↦ by
    rw [Finset.sum_eq_single y (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp
  rw [hs, hs, hs]
  have h0 : appendQMax q U 0 = 0 := by rw [appendQMax_zero, hU0]
  have hp : appendQMax q U (Fin.last n).castSucc = U (Fin.last n) := by simp [appendQMax]
  have hl : appendQMax q U (Fin.last (n + 1)) = (q : ℝ) * U (Fin.last n) := by simp [appendQMax]
  rw [h0, hp, hl]; push_cast; ring

private lemma strictMono_appendQMax {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) {U : Fin (n + 1) → ℝ}
    (hU : StrictMono U) (hU0 : U 0 = 0) : StrictMono (appendQMax q U) := by
  have hUl_pos : 0 < U (Fin.last n) := hU0 ▸ hU (Fin.pos_iff_ne_zero.mpr (by
    intro h; have := congrArg Fin.val h; simp at this; omega))
  refine Fin.strictMono_iff_lt_succ.mpr fun x ↦ Fin.lastCases ?_ (fun j ↦ ?_) x
  · change appendQMax q U (Fin.last n).castSucc < appendQMax q U (Fin.last (n + 1))
    simp only [appendQMax, Fin.snoc_castSucc, Fin.snoc_last]
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  · change appendQMax q U j.castSucc.castSucc < appendQMax q U j.succ.castSucc
    simp only [appendQMax, Fin.snoc_castSucc]
    exact hU j.castSucc_lt_succ

private lemma zeroProfile_appendQMax_iff {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    {U : Fin (n + 1) → ℝ} (hU : StrictMono U) (hU0 : U 0 = 0) (γ : Fin (n + 2) → ℤ) :
    γ ∈ zeroProfile q (appendQMax q U) ↔
      (γ (Fin.last (n + 1)) = 0 ∧ γ ∘ Fin.castSucc ∈ zeroProfile q U) ∨
      γ = appendQMaxRel n q ∨ γ = -appendQMaxRel n q := by
  set C : ℝ := U (Fin.last n)
  have hC_pos : 0 < C := hU0 ▸ hU (Fin.pos_iff_ne_zero.mpr (by
    intro h; have := congrArg Fin.val h; simp at this; omega))
  constructor
  · rintro ⟨hbal, hmass, hdot⟩
    have pos_last : ∀ ν : Fin (n + 2) → ℤ, IsBalanced ν → balancedMass ν ≤ q →
        dotReal (appendQMax q U) ν = 0 → 1 ≤ ν (Fin.last (n + 1)) → ν = appendQMaxRel n q :=
      fun ν hνb hνm hνd ha1 ↦ by
        set a : ℕ := (ν (Fin.last (n + 1))).toNat
        have ha_cast : (a : ℤ) = ν (Fin.last (n + 1)) := Int.toNat_of_nonneg (by omega)
        have ha_pos : 1 ≤ a := by omega
        have hn_last : (-ν (Fin.last (n + 1))).toNat = 0 := by omega
        have hPN_dot : (a : ℝ) * ((q : ℝ) * C) +
            ∑ x : Fin (n + 1), ((ν x.castSucc).toNat : ℝ) * U x =
            ∑ x : Fin (n + 1), ((-ν x.castSucc).toNat : ℝ) * U x := by
          rw [dotReal_def, Fin.sum_univ_castSucc] at hνd
          simp only [appendQMax, Fin.snoc_castSucc, Fin.snoc_last] at hνd
          have hdecomp : ∀ x : Fin (n + 1),
              (ν x.castSucc : ℝ) * U x =
                ((ν x.castSucc).toNat : ℝ) * U x - ((-ν x.castSucc).toNat : ℝ) * U x :=
            fun x ↦ by
              have hx : (ν x.castSucc : ℝ) =
                  ((ν x.castSucc).toNat : ℝ) - ((-ν x.castSucc).toNat : ℝ) := by
                exact_mod_cast (show ν x.castSucc =
                  ((ν x.castSucc).toNat : ℤ) - ((-ν x.castSucc).toNat : ℤ) by omega)
              rw [hx, sub_mul]
          have hlastR : (ν (Fin.last (n + 1)) : ℝ) = (a : ℝ) := by exact_mod_cast ha_cast.symm
          rw [Finset.sum_congr rfl (fun x _ ↦ hdecomp x), Finset.sum_sub_distrib, hlastR] at hνd
          linarith
        have hU_nn : ∀ x : Fin (n + 1), 0 ≤ U x := fun x ↦ hU0 ▸ hU.monotone (Fin.zero_le x)
        have hU_le : ∀ x : Fin (n + 1), U x ≤ C := fun x ↦ hU.monotone (Fin.le_last x)
        have hP_nn : 0 ≤ ∑ x : Fin (n + 1), ((ν x.castSucc).toNat : ℝ) * U x :=
          Finset.sum_nonneg fun x _ ↦ mul_nonneg (by positivity) (hU_nn x)
        have hN_sum_le : ∑ x : Fin (n + 1), (-ν x.castSucc).toNat ≤ q := by
          have hm := hνb.balancedMass_neg_eq.symm.trans (balancedMass_def (-ν))
          rw [Fin.sum_univ_castSucc] at hm
          simp only [Pi.neg_apply, hn_last, add_zero] at hm
          exact hm.symm ▸ hνm
        have hN_sum_R : ∑ x : Fin (n + 1), ((-ν x.castSucc).toNat : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast hN_sum_le
        have hN_le : ∑ x : Fin (n + 1), ((-ν x.castSucc).toNat : ℝ) * U x ≤ (q : ℝ) * C := by
          calc ∑ x : Fin (n + 1), ((-ν x.castSucc).toNat : ℝ) * U x
              ≤ ∑ x : Fin (n + 1), ((-ν x.castSucc).toNat : ℝ) * C :=
                Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hU_le x) (by positivity)
            _ = (∑ x : Fin (n + 1), ((-ν x.castSucc).toNat : ℝ)) * C :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ (q : ℝ) * C := mul_le_mul_of_nonneg_right hN_sum_R hC_pos.le
        have ha_le1 : (a : ℝ) ≤ 1 := by
          have hqc : 0 < (q : ℝ) * C := mul_pos (by positivity) hC_pos
          nlinarith
        have ha1_eq : a = 1 := by
          have : a ≤ 1 := by exact_mod_cast ha_le1
          omega
        have hP_sum0 : ∑ x : Fin (n + 1), ((ν x.castSucc).toNat : ℝ) * U x = 0 := by
          rw [ha1_eq, Nat.cast_one, one_mul] at hPN_dot; linarith
        have hP_each0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
          mul_nonneg (by positivity) (hU_nn x))).mp hP_sum0
        have hP_zero : ∀ x : Fin (n + 1), x ≠ 0 → (ν x.castSucc).toNat = 0 := fun x hx ↦ by
          have hUx : 0 < U x := hU0 ▸ hU (Fin.pos_iff_ne_zero.mpr hx)
          have hm0 := (mul_eq_zero.mp (hP_each0 x (Finset.mem_univ x))).resolve_right hUx.ne'
          exact Nat.cast_eq_zero.mp hm0
        have hN_sum_eq_q : ∑ x : Fin (n + 1), ((-ν x.castSucc).toNat : ℝ) = (q : ℝ) := by
          apply le_antisymm hN_sum_R
          have h1 : (q : ℝ) * C ≤ (∑ x : Fin (n + 1), ((-ν x.castSucc).toNat : ℝ)) * C := by
            calc (q : ℝ) * C
                = ∑ x : Fin (n + 1), ((-ν x.castSucc).toNat : ℝ) * U x := by
                  rw [ha1_eq, Nat.cast_one, one_mul, hP_sum0, add_zero] at hPN_dot; exact hPN_dot
              _ ≤ ∑ x : Fin (n + 1), ((-ν x.castSucc).toNat : ℝ) * C :=
                  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hU_le x) (by positivity)
              _ = (∑ x : Fin (n + 1), ((-ν x.castSucc).toNat : ℝ)) * C :=
                  (Finset.sum_mul _ _ _).symm
          exact le_of_mul_le_mul_right h1 hC_pos
        have hN_eq_sum : ∑ x : Fin (n + 1), ((-ν x.castSucc).toNat : ℝ) * U x =
            ∑ x : Fin (n + 1), ((-ν x.castSucc).toNat : ℝ) * C := by
          rw [← Finset.sum_mul, hN_sum_eq_q]
          rw [ha1_eq, Nat.cast_one, one_mul, hP_sum0, add_zero] at hPN_dot
          exact hPN_dot.symm
        have hN_each := (Finset.sum_eq_sum_iff_of_le (fun x _ ↦
          mul_le_mul_of_nonneg_left (hU_le x) (by positivity))).mp hN_eq_sum
        have hN_zero : ∀ x : Fin (n + 1), x ≠ Fin.last n → (-ν x.castSucc).toNat = 0 :=
          fun x hx ↦ by
            have hlt : U x < C := hU (lt_of_le_of_ne (Fin.le_last x) hx)
            have heq := hN_each x (Finset.mem_univ x)
            have : ((-ν x.castSucc).toNat : ℝ) = 0 := by nlinarith
            exact Nat.cast_eq_zero.mp this
        have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hν_penult : ν (Fin.last n).castSucc = -(q : ℤ) := by
          have hp_l : (ν (Fin.last n).castSucc).toNat = 0 := hP_zero (Fin.last n) h0_ne_last.symm
          have hns : ∑ x : Fin (n + 1), (-ν x.castSucc).toNat = q := by exact_mod_cast hN_sum_eq_q
          rw [Finset.sum_eq_single (Fin.last n) (fun x _ hx ↦ hN_zero x hx) (by simp)] at hns
          omega
        have hν_last : ν (Fin.last (n + 1)) = 1 := by rw [← ha_cast, ha1_eq]; rfl
        have hν0 : ν 0 = (q : ℤ) - 1 := by
          have hs := (isBalanced_iff ν).mp hνb
          rw [Fin.sum_univ_castSucc, hν_last] at hs
          have hmid_sum : ∑ x : Fin (n + 1), ν x.castSucc = ν 0 + ν (Fin.last n).castSucc := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
              ← Finset.add_sum_erase _ _
                (Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩)]
            have hrest : ∑ x ∈ (Finset.univ.erase 0).erase (Fin.last n), ν x.castSucc = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by
                have hx_ne_l : x ≠ Fin.last n := (Finset.mem_erase.mp hx).1
                have hx_ne_0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                have hp_x := hP_zero x hx_ne_0
                have hn_x := hN_zero x hx_ne_l
                omega
            rw [hrest, add_zero]; rfl
          rw [hmid_sum, hν_penult] at hs; omega
        ext y
        refine Fin.lastCases (by rw [hν_last, appendQMaxRel_apply_last]) (fun x ↦ ?_) y
        by_cases hx0 : x = 0
        · subst hx0; change ν 0 = appendQMaxRel n q 0
          rw [hν0, appendQMaxRel_apply_zero hn q]
        · by_cases hxl : x = Fin.last n
          · subst hxl; rw [hν_penult, appendQMaxRel_apply_penult hn q]
          · have hp_x := hP_zero x hx0
            have hn_x := hN_zero x hxl
            have hzx : ν x.castSucc = 0 := by omega
            have hne0 : x.castSucc ≠ 0 := fun h ↦ hx0 (Fin.ext (by simpa using congrArg Fin.val h))
            have hnep : x.castSucc ≠ (Fin.last n).castSucc := fun h ↦ hxl (Fin.castSucc_inj.mp h)
            rw [hzx, appendQMaxRel_apply_other q hne0 hnep (Fin.castSucc_ne_last x)]
    rcases lt_trichotomy (γ (Fin.last (n + 1))) 0 with hneg | h0 | hpos
    · right; right
      have heq := pos_last (-γ) hbal.neg (by rwa [hbal.balancedMass_neg_eq])
        (by rw [dotReal_neg_right, hdot, neg_zero]) (by simp; omega)
      ext y; simpa using congrArg Neg.neg (congrFun heq y)
    · left; refine ⟨h0, ?_, ?_, ?_⟩
      · rw [isBalanced_iff]
        have hs := (isBalanced_iff γ).mp hbal
        rw [Fin.sum_univ_castSucc, h0, add_zero] at hs; exact hs
      · have hm : balancedMass (γ ∘ Fin.castSucc) = balancedMass γ := by
          rw [balancedMass_def, balancedMass_def,
            Fin.sum_univ_castSucc (f := fun y ↦ (γ y).toNat), h0]; simp
        exact hm.le.trans hmass
      · rw [dotReal_def, Fin.sum_univ_castSucc, h0, Int.cast_zero, zero_mul, add_zero] at hdot
        simpa [dotReal_def, appendQMax] using hdot
    · right; left
      exact pos_last γ hbal hmass hdot hpos
  · have hrel : appendQMaxRel n q ∈ zeroProfile q (appendQMax q U) :=
      ⟨isBalanced_appendQMaxRel n q, (balancedMass_appendQMaxRel hn (by omega)).le,
        dotReal_appendQMax_appendQMaxRel hU0⟩
    rintro (⟨h0, hbal_c, hmass_c, hdot_c⟩ | rfl | rfl)
    · refine ⟨?_, ?_, ?_⟩
      · rw [isBalanced_iff, Fin.sum_univ_castSucc, h0, add_zero]
        exact (isBalanced_iff _).mp hbal_c
      · have hm : balancedMass γ = balancedMass (γ ∘ Fin.castSucc) := by
          rw [balancedMass_def, balancedMass_def, Fin.sum_univ_castSucc, h0]; simp
        exact hm.le.trans hmass_c
      · rw [dotReal_def, Fin.sum_univ_castSucc, h0, Int.cast_zero, zero_mul, add_zero]
        simpa [dotReal_def, appendQMax] using hdot_c
    · exact hrel
    · exact ⟨hrel.1.neg, by rw [hrel.1.balancedMass_neg_eq]; exact hrel.2.1,
        by rw [dotReal_neg_right, hrel.2.2, neg_zero]⟩

private lemma shortRelRank_appendQMax {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    {T : Fin (n + 1) → ℝ} (hT : StrictMono T) (hT0 : T 0 = 0) :
    shortRelRank q (appendQMax q T) = shortRelRank q T + 1 := by
  let r := shortRelRank q T
  obtain ⟨b₀, hb_mem, hb_li, hb_span⟩ := exists_zeroProfile_basis q T
  let b_ext : Fin (r + 1) → (Fin (n + 2) → ℤ) :=
    Fin.snoc (fun j ↦ (Fin.snoc (b₀ j) 0 : Fin (n + 2) → ℤ)) (appendQMaxRel n q)
  have hb_ext_mem : ∀ k : Fin (r + 1), b_ext k ∈ zeroProfile q (appendQMax q T) := fun k ↦
    Fin.lastCases
      (by simp only [b_ext, Fin.snoc_last]
          exact (zeroProfile_appendQMax_iff hn hq hT hT0 _).mpr (Or.inr (Or.inl rfl)))
      (fun j ↦ by
        simp only [b_ext, Fin.snoc_castSucc]
        refine (zeroProfile_appendQMax_iff hn hq hT hT0 _).mpr (Or.inl ⟨by simp, ?_⟩)
        have hcomp : (Fin.snoc (b₀ j) 0 : Fin (n + 2) → ℤ) ∘ Fin.castSucc = b₀ j := by
          ext x; simp
        rw [hcomp]; exact hb_mem j) k
  let u_ext : Fin (r + 1) → (Fin (n + 1) → ℚ) := fun k x ↦ (deleteZero (b_ext k) x : ℚ)
  have hu_li : LinearIndependent ℚ u_ext := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hclast : c (Fin.last r) = 0 := by
      have hl := congrFun hc (Fin.last n)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fin.sum_univ_castSucc] at hl
      have hprev : ∀ j : Fin r, u_ext j.castSucc (Fin.last n) = 0 := fun j ↦ by
        change (b_ext j.castSucc (Fin.last (n + 1)) : ℚ) = 0
        simp [b_ext]
      have htop : u_ext (Fin.last r) (Fin.last n) = 1 := by
        change (b_ext (Fin.last r) (Fin.last (n + 1)) : ℚ) = 1
        simp [b_ext, appendQMaxRel_apply_last]
      rw [Finset.sum_eq_zero (fun j _ ↦ by rw [hprev j, mul_zero]), zero_add, htop, mul_one] at hl
      exact hl
    rw [Fin.sum_univ_castSucc, hclast, zero_smul, add_zero] at hc
    have hc_init : ∀ j : Fin r, c j.castSucc = 0 :=
      Fintype.linearIndependent_iff.mp hb_li (fun j ↦ c j.castSucc) (by
        ext i
        have hi := congrFun hc i.castSucc
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hi
        dsimp only [u_ext]
        rw [deleteZero_apply, deleteZero_apply, ← Fin.castSucc_succ]
        simp only [b_ext, Fin.snoc_castSucc])
    intro k; exact Fin.lastCases hclast hc_init k
  have hspan_eq : Submodule.span ℚ (Set.range u_ext) = shortRelSubspace q (appendQMax q T) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact deleteZero_mem_shortRelSubspace (hb_ext_mem k)
    rw [shortRelSubspace_def, Submodule.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    rcases (zeroProfile_appendQMax_iff hn hq hT hT0 γ).mp hγ with ⟨h0, hγ_c⟩ | rfl | rfl
    · have hmem_T : (fun i : Fin n ↦ (deleteZero (γ ∘ Fin.castSucc) i : ℚ)) ∈
          Submodule.span ℚ (Set.range fun j i ↦ (deleteZero (b₀ j) i : ℚ)) :=
        hb_span ▸ deleteZero_mem_shortRelSubspace hγ_c
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℚ |>.mp hmem_T
      refine Submodule.mem_span_range_iff_exists_fun ℚ |>.mpr
        ⟨(Fin.snoc c 0 : Fin (r + 1) → ℚ), ?_⟩
      ext x
      rw [Finset.sum_apply, Fin.sum_univ_castSucc]
      simp only [Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
      refine Fin.lastCases ?_ (fun i ↦ ?_) x
      · rw [deleteZero_apply, show (Fin.last n).succ = Fin.last (n + 1) from rfl, h0, Int.cast_zero]
        exact Finset.sum_eq_zero fun j _ ↦ by
          dsimp only [u_ext]
          rw [deleteZero_apply, show (Fin.last n).succ = Fin.last (n + 1) from rfl]
          simp [b_ext]
      · have hi := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, deleteZero_apply,
          Function.comp_apply] at hi
        rw [deleteZero_apply]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hi
        dsimp only [u_ext]
        rw [deleteZero_apply, ← Fin.castSucc_succ]
        simp only [b_ext, Fin.snoc_castSucc]
    · exact Submodule.subset_span ⟨Fin.last r, by ext x; simp [u_ext, b_ext]⟩
    · have hneg_eq : (fun i : Fin (n + 1) ↦ (deleteZero (-appendQMaxRel n q) i : ℚ)) =
          -u_ext (Fin.last r) := by
        ext x; simp [u_ext, b_ext, deleteZero_apply]
      rw [hneg_eq]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨Fin.last r, rfl⟩)
  rw [shortRelRank_def, ← hspan_eq, finrank_span_eq_card hu_li, Fintype.card_fin]

/-- **Lemma (`M-lem:append-qmax`, lines 1514–1547)**: for `1 ≤ n` (`m = n + 1 ≥ 2`), `2 ≤ q`, and
any strictly increasing `T : Fin (n + 1) → ℝ` with `T 0 = 0`:
1. The only new primitive `q`-relation of `appendQMax q T` is `±appendQMaxRel n q`.
2. `shortRelRank q (appendQMax q T) = shortRelRank q T + 1`.
3. Every primitive `q`-model `S` of `T` lifts via `appendQMaxInt q S` to a primitive `q`-model of
   `appendQMax q T` of diameter `q * alphabetDiam S`.
4. `minModelDiam q (appendQMax q T) = q * minModelDiam q T`. -/
theorem append_qmax_exact {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    {T : Fin (n + 1) → ℝ} (hT : StrictMono T) (hT0 : T 0 = 0) :
    StrictMono (appendQMax q T) ∧
    alphabetGcd (appendQMaxRel n q) = 1 ∧
    (∀ γ, γ ∈ zeroProfile q (appendQMax q T) ↔
      (γ (Fin.last (n + 1)) = 0 ∧ γ ∘ Fin.castSucc ∈ zeroProfile q T) ∨
      γ = appendQMaxRel n q ∨ γ = -appendQMaxRel n q) ∧
    shortRelRank q (appendQMax q T) = shortRelRank q T + 1 ∧
    (∀ S : Fin (n + 1) → ℤ, IsPrimitiveAlphabet S → IsOrderModel q T S →
      IsPrimitiveAlphabet (appendQMaxInt q S) ∧
      IsOrderModel q (appendQMax q T) (appendQMaxInt q S) ∧
      alphabetDiam (appendQMaxInt q S) = q * alphabetDiam S) ∧
    minModelDiam q (appendQMax q T) = q * minModelDiam q T := by
  have hsm_app := strictMono_appendQMax hn hq hT hT0
  have hmod_lift : ∀ S : Fin (n + 1) → ℤ, IsPrimitiveAlphabet S → IsOrderModel q T S →
      IsPrimitiveAlphabet (appendQMaxInt q S) ∧
      IsOrderModel q (appendQMax q T) (appendQMaxInt q S) ∧
      alphabetDiam (appendQMaxInt q S) = q * alphabetDiam S := by
    intro S hS_prim hS_mod
    have hS0 : S 0 = 0 := (isPrimitiveAlphabet_iff S).mp hS_prim |>.1
    have hS_sm : StrictMono S := hS_mod.strictMono_int
    let SR : Fin (n + 1) → ℝ := fun x ↦ (S x : ℝ)
    have hSR_sm : StrictMono SR := fun a b hab ↦ Int.cast_lt.mpr (hS_sm hab)
    have hSR0 : SR 0 = 0 := by simp [SR, hS0]
    have hcast_eq : (fun y ↦ (appendQMaxInt q S y : ℝ)) = appendQMax q SR := by
      ext y; refine Fin.lastCases (by simp [appendQMaxInt, appendQMax, SR])
        (fun x ↦ by simp [appendQMaxInt, appendQMax, SR]) y
    have hS_app_sm : StrictMono (appendQMaxInt q S) := fun a b hab ↦
      (Int.cast_lt (R := ℝ)).mp (by
        rw [congrFun hcast_eq a, congrFun hcast_eq b]
        exact strictMono_appendQMax hn hq hSR_sm hSR0 hab)
    have hmod_app : IsOrderModel q (appendQMax q T) (appendQMaxInt q S) := by
      refine ⟨hsm_app, strictMono_appendQMax hn hq hSR_sm hSR0 |> (hcast_eq ▸ ·),
        fun γ hbal hmass ↦ ?_⟩
      rw [hcast_eq]
      have h1 := zeroProfile_appendQMax_iff hn hq hT hT0 γ
      have h2 := zeroProfile_appendQMax_iff hn hq hSR_sm hSR0 γ
      have hprof_iff :
          γ ∘ Fin.castSucc ∈ zeroProfile q T ↔ γ ∘ Fin.castSucc ∈ zeroProfile q SR := by
        simp only [zeroProfile_def, Set.mem_ofPred]
        refine and_congr_right fun hb_c ↦ and_congr_right fun hm_c ↦ ?_
        exact hS_mod.2.2 (γ ∘ Fin.castSucc) hb_c hm_c
      exact ⟨fun hdT ↦ ((h2.mpr ((h1.mp ⟨hbal, hmass, hdT⟩).imp
        (fun ⟨hz, hm⟩ ↦ ⟨hz, hprof_iff.mp hm⟩) id)).2).2,
        fun hdS ↦ ((h1.mpr ((h2.mp ⟨hbal, hmass, hdS⟩).imp
          (fun ⟨hz, hm⟩ ↦ ⟨hz, hprof_iff.mpr hm⟩) id)).2).2⟩
    have h0_int : appendQMaxInt q S 0 = 0 := by
      change (Fin.snoc S ((q : ℤ) * S (Fin.last n)) : Fin (n + 2) → ℤ)
        (0 : Fin (n + 1)).castSucc = 0
      rw [Fin.snoc_castSucc, hS0]
    have hprim_app : IsPrimitiveAlphabet (appendQMaxInt q S) := by
      rw [isPrimitiveAlphabet_iff]
      refine ⟨h0_int, Nat.dvd_one.mp ?_⟩
      rw [← (isPrimitiveAlphabet_iff S).mp hS_prim |>.2]
      refine Finset.dvd_gcd fun x _ ↦ ?_
      simpa [appendQMaxInt] using Finset.gcd_dvd
        (f := fun y : Fin (n + 2) ↦ (appendQMaxInt q S y).natAbs) (Finset.mem_univ x.castSucc)
    have hSl_nn : 0 ≤ S (Fin.last n) := hS0 ▸ hS_sm.monotone (Fin.zero_le _)
    have hdiam_app : alphabetDiam (appendQMaxInt q S) = q * alphabetDiam S := by
      rw [alphabetDiam_succ, alphabetDiam_succ, hS0, sub_zero]
      have hl : appendQMaxInt q S (Fin.last (n + 1)) = (q : ℤ) * S (Fin.last n) := by
        simp [appendQMaxInt]
      rw [h0_int, hl, sub_zero, Int.toNat_mul (by omega) hSl_nn, Int.toNat_natCast]
    exact ⟨hprim_app, hmod_app, hdiam_app⟩
  refine ⟨hsm_app, alphabetGcd_appendQMaxRel n q, zeroProfile_appendQMax_iff hn hq hT hT0,
    shortRelRank_appendQMax hn hq hT hT0, hmod_lift, ?_⟩
  obtain ⟨S_min, hSm_mod, hSm_prim, hSm_diam⟩ :=
    exists_primitive_isOrderModel_alphabetDiam_eq_minModelDiam (by omega : 2 ≤ n + 1)
      (exists_isOrderModel q hT)
  obtain ⟨_, hmod_up, hdiam_up⟩ := hmod_lift S_min hSm_prim hSm_mod
  refine le_antisymm ((minModelDiam_le hmod_up).trans_eq (hdiam_up.trans (by rw [hSm_diam])))
    (le_minModelDiam ⟨_, hmod_up⟩ fun S' hS' ↦ ?_)
  let S₁ : Fin (n + 2) → ℤ := fun y ↦ S' y + (-S' 0)
  have hS₁_mod : IsOrderModel q (appendQMax q T) S₁ := isOrderModel_add_const (-S' 0) hS'
  have hS₁_sm : StrictMono S₁ := hS₁_mod.strictMono_int
  have hS₁0 : S₁ 0 = 0 := by simp [S₁]
  have hS₁_diam : alphabetDiam S₁ = alphabetDiam S' := alphabetDiam_add_const S' (-S' 0)
  let S_old : Fin (n + 1) → ℤ := S₁ ∘ Fin.castSucc
  have hT_comp : appendQMax q T ∘ Fin.castSucc = T := by ext x; simp [appendQMax]
  have hS_old_mod : IsOrderModel q T S_old :=
    hT_comp ▸ hS₁_mod.comp (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h)
  have hrel_mem : appendQMaxRel n q ∈ zeroProfile q (appendQMax q T) :=
    (zeroProfile_appendQMax_iff hn hq hT hT0 _).mpr (Or.inr (Or.inl rfl))
  have hdot_rel : dotInt S₁ (appendQMaxRel n q) = 0 :=
    ((isOrderModel_iff_int.mp hS₁_mod).2.2 _ hrel_mem.1 hrel_mem.2.1).mp hrel_mem.2.2
  rw [dotInt_def, appendQMaxRel_def] at hdot_rel
  simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hdot_rel
  have hs : ∀ (y : Fin (n + 2)) (c : ℤ),
      ∑ x : Fin (n + 2), (Pi.single y c : Fin (n + 2) → ℤ) x * S₁ x = c * S₁ y := fun y c ↦ by
    rw [Finset.sum_eq_single y (fun x _ hx ↦ by simp [hx]) (by simp)]; simp
  rw [hs, hs, hs, hS₁0, mul_zero, one_mul] at hdot_rel
  have hlast_eq : S₁ (Fin.last (n + 1)) = (q : ℤ) * S_old (Fin.last n) := by
    dsimp [S_old]; linarith
  have hSo0 : S_old 0 = 0 := hS₁0
  have hSol_nn : 0 ≤ S_old (Fin.last n) := hSo0 ▸ hS_old_mod.strictMono_int.monotone (Fin.zero_le _)
  have hdiam_eq : alphabetDiam S₁ = q * alphabetDiam S_old := by
    rw [alphabetDiam_succ, alphabetDiam_succ, hS₁0, hSo0, sub_zero, sub_zero, hlast_eq,
      Int.toNat_mul (by omega) hSol_nn, Int.toNat_natCast]
  rw [← hS₁_diam, hdiam_eq]
  exact Nat.mul_le_mul_left q (minModelDiam_le hS_old_mod)

/-- **Monotone universal lower bound (`M-lem:append-qmax`, line 1522)**: for `2 ≤ m` and `2 ≤ q`,
`q * universalModelDiam m q ≤ universalModelDiam (m + 1) q`. -/
theorem universalModelDiam_mul_le_succ {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) :
    q * universalModelDiam m q ≤ universalModelDiam (m + 1) q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨T₀, hT₀, hT₀_diam⟩ := exists_minModelDiam_eq_universalModelDiam (n + 1) q
  let T : Fin (n + 1) → ℝ := fun x ↦ T₀ x + (-T₀ 0)
  have hT_eqv : IsOrderEquiv q T₀ T := isOrderEquiv_add_const_right hT₀ (-T₀ 0)
  have hT_sm : StrictMono T := hT_eqv.2.1
  have hT0 : T 0 = 0 := by simp [T]
  have hT_diam : minModelDiam q T = universalModelDiam (n + 1) q := by
    have heq : minModelDiam q T₀ = minModelDiam q T := by
      simp only [minModelDiam_def]; congr 1; ext d
      exact ⟨fun ⟨S, hS, hd⟩ ↦ ⟨S, hT_eqv.symm.trans hS, hd⟩,
        fun ⟨S, hS, hd⟩ ↦ ⟨S, hT_eqv.trans hS, hd⟩⟩
    exact heq.symm.trans hT₀_diam
  have happ := append_qmax_exact (by omega : 1 ≤ n) hq hT_sm hT0
  rw [← hT_diam, ← happ.2.2.2.2.2]
  exact minModelDiam_le_universalModelDiam happ.1

end AppendQMax

end Papers.arxiv_2609_08915
