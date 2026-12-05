module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Fransson, A. P. Sowa,
   "Entanglement-Inducing Quantum Markov Processes", arXiv:2609.21438 (v1),
   https://arxiv.org/abs/2609.21438. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Divisors

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dirichlet Convolution, Shannon Entropy, and Discrete Dirichlet Markov Processes

Formalizes Section 2 and Subsection 2.1 of J. Fransson and A. P. Sowa, *Entanglement-Inducing
Quantum Markov Processes* (`arXiv:2609.21438v1`, `DSM_Erdos_Kac_main_CURRENT_TO_MODIFY.tex`,
lines 131–229): `\label{Dirichlet_PQ}`, Lemma 1, and the
repaired maximum-support theorem plus counterexample for Sec. 2.1 (line 228, `arXiv:2609.21438v1`).
-/

@[expose] public section

open scoped BigOperators ENNReal
open Filter InformationTheory

namespace Papers.arxiv_2609_21438

section DirichletConvolution

/-- Dirichlet convolution $P \star Q$ of probability mass functions on $\mathbb{N}^+$. -/
noncomputable def dirichletConv (P Q : PMF ℕ+) : PMF ℕ+ := (P.prod Q).map fun z ↦ z.1 * z.2
/-- Definitional unfolding of `dirichletConv`. -/
theorem dirichletConv_def (P Q : PMF ℕ+) :
    dirichletConv P Q = (P.prod Q).map fun z ↦ z.1 * z.2 := rfl
private theorem dirichletConv_eq_bind (P Q : PMF ℕ+) :
    dirichletConv P Q = P.bind fun a ↦ Q.bind fun b ↦ PMF.pure (a * b) := by
  classical
  ext n; simp only [dirichletConv_def, PMF.map_apply, PMF.prod_apply, PMF.bind_apply,
    PMF.pure_apply, tsum_prod']
  refine tsum_congr fun a ↦ ?_; rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun b ↦ by by_cases h : n = a * b <;> simp [h]

/-- Infinite-sum formula for `(dirichletConv P Q) n` over `ℕ+ × ℕ+`. -/
theorem dirichletConv_apply_eq_tsum (P Q : PMF ℕ+) (n : ℕ+) :
    dirichletConv P Q n = ∑' z : ℕ+ × ℕ+, if z.1 * z.2 = n then P z.1 * Q z.2 else 0 := by
  classical
  exact (PMF.map_apply _ _ n).trans <| tsum_congr fun z ↦ by simp [PMF.prod_apply, eq_comm]

/-- Divisor-sum formula: $(P \star Q)(n) = \sum_{d \mid n} P(d)\, Q(n / d)$. -/
theorem dirichletConv_apply (P Q : PMF ℕ+) (n : ℕ+) :
    dirichletConv P Q n =
      ∑ d ∈ (n : ℕ).divisors, P (Nat.toPNat' d) * Q (Nat.toPNat' ((n : ℕ) / d)) := by
  rw [dirichletConv_apply_eq_tsum]
  let φ : ℕ → ℕ+ × ℕ+ := fun d ↦ (d.toPNat', ((n : ℕ) / d).toPNat')
  rw [tsum_eq_sum (s := (n : ℕ).divisors.image φ) (fun z hz ↦ ?_), Finset.sum_image]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have h1 := Nat.pos_of_mem_divisors hd; have hdvd := (Nat.mem_divisors.mp hd).1
    have hmul : d.toPNat' * ((n : ℕ) / d).toPNat' = n := PNat.eq <| by
      rw [PNat.mul_coe, PNat.toPNat'_coe h1,
        PNat.toPNat'_coe (Nat.div_pos (Nat.le_of_dvd n.pos hdvd) h1), Nat.mul_div_cancel' hdvd]
    simp [φ, hmul]
  · intro a ha b hb hab; simpa [φ, PNat.toPNat'_coe (Nat.pos_of_mem_divisors ha),
      PNat.toPNat'_coe (Nat.pos_of_mem_divisors hb)] using congrArg (fun p ↦ (p.1 : ℕ)) hab
  · split_ifs with hmul
    · exact (hz (Finset.mem_image.mpr ⟨(z.1 : ℕ), Nat.mem_divisors.mpr ⟨⟨(z.2 : ℕ),
        by rw [← PNat.mul_coe, hmul]⟩, n.ne_zero⟩, Prod.ext (PNat.coe_toPNat' z.1) (by
          simp [φ, ← hmul, PNat.mul_coe, Nat.mul_div_cancel_left _ z.1.pos,
            PNat.coe_toPNat'])⟩)).elim
    · rfl

/-- Real-valued divisor-sum formula for Dirichlet convolution. -/
theorem dirichletConv_apply_toReal (P Q : PMF ℕ+) (n : ℕ+) :
    (dirichletConv P Q n).toReal = ∑ d ∈ (n : ℕ).divisors,
      (P (Nat.toPNat' d)).toReal * (Q (Nat.toPNat' ((n : ℕ) / d))).toReal := by
  rw [dirichletConv_apply, ENNReal.toReal_sum fun _ _ ↦
    ENNReal.mul_ne_top (P.apply_ne_top _) (Q.apply_ne_top _)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Value of Dirichlet convolution at $1$: $(P \star Q)(1) = P(1)\, Q(1)$. -/
@[simp] theorem dirichletConv_apply_one (P Q : PMF ℕ+) : dirichletConv P Q 1 = P 1 * Q 1 := by
  rw [dirichletConv_apply]; simp [show Nat.toPNat' 1 = 1 from rfl]
/-- Commutativity of Dirichlet convolution: $P \star Q = Q \star P$. -/
theorem dirichletConv_comm (P Q : PMF ℕ+) : dirichletConv P Q = dirichletConv Q P := by
  rw [dirichletConv_eq_bind, dirichletConv_eq_bind, PMF.bind_comm]
  congr 1; funext b; congr 1; funext a; rw [mul_comm]
/-- Associativity of Dirichlet convolution: $(P \star Q) \star R = P \star (Q \star R)$. -/
theorem dirichletConv_assoc (P Q R : PMF ℕ+) :
    dirichletConv (dirichletConv P Q) R = dirichletConv P (dirichletConv Q R) := by
  simp only [dirichletConv_eq_bind, PMF.bind_bind, PMF.pure_bind, mul_assoc]
/-- Left Dirichlet convolution by `PMF.pure k` pushes mass forward via multiplication by `k`. -/
theorem dirichletConv_pure_left (k : ℕ+) (Q : PMF ℕ+) :
    dirichletConv (PMF.pure k) Q = Q.map (k * ·) := by
  rw [dirichletConv_eq_bind, PMF.pure_bind, ← PMF.bind_pure_comp]; rfl
/-- Left identity for Dirichlet convolution: $\delta_1 \star Q = Q$. -/
@[simp] theorem dirichletConv_pure_one_left (Q : PMF ℕ+) : dirichletConv (PMF.pure 1) Q = Q := by
  rw [dirichletConv_eq_bind, PMF.pure_bind]; simp [PMF.bind_pure]
/-- Right identity for Dirichlet convolution: $P \star \delta_1 = P$. -/
@[simp] theorem dirichletConv_pure_one_right (P : PMF ℕ+) : dirichletConv P (PMF.pure 1) = P := by
  rw [dirichletConv_comm, dirichletConv_pure_one_left]

/-- Lower-triangular Markov matrix $\hat{P}$: $\hat{P}_{n, m} = P(n / m)$ if $m \mid n$ else $0$. -/
noncomputable def dirichletMatrix (P : PMF ℕ+) (n m : ℕ+) : ℝ :=
  if h : (m : ℕ) ∣ (n : ℕ) then
    (P ⟨(n : ℕ) / (m : ℕ), Nat.div_pos (Nat.le_of_dvd n.pos h) m.pos⟩).toReal else 0
/-- Definitional unfolding of `dirichletMatrix`. -/
theorem dirichletMatrix_def (P : PMF ℕ+) (n m : ℕ+) : dirichletMatrix P n m =
    if h : (m : ℕ) ∣ (n : ℕ) then
      (P ⟨(n : ℕ) / (m : ℕ), Nat.div_pos (Nat.le_of_dvd n.pos h) m.pos⟩).toReal else 0 := rfl
/-- Every entry of $\hat{P}$ is nonnegative. -/
theorem dirichletMatrix_nonneg (P : PMF ℕ+) (n m : ℕ+) : 0 ≤ dirichletMatrix P n m := by
  rw [dirichletMatrix_def]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
/-- Lower-triangularity: $\hat{P}_{n, m} = 0$ whenever $n < m$. -/
theorem dirichletMatrix_eq_zero_of_lt (P : PMF ℕ+) {n m : ℕ+} (h : n < m) :
    dirichletMatrix P n m = 0 := dite_eq_right fun hdvd ↦ not_le_of_gt h (Nat.le_of_dvd n.pos hdvd)

private theorem hasSum_pmf_toReal (P : PMF ℕ+) : HasSum (fun k : ℕ+ ↦ (P k).toReal) 1 :=
  (show ∑' k : ℕ+, (P k).toReal = 1 by
    rw [← ENNReal.tsum_toReal_eq (fun k ↦ P.apply_ne_top k), P.tsum_coe, ENNReal.toReal_one]) ▸
    (ENNReal.summable_toReal P.tsum_coe_ne_top).hasSum

/-- $\hat{P}$ is column-stochastic (a Markov matrix): every column sums to $1$. -/
theorem tsum_dirichletMatrix_col (P : PMF ℕ+) (m : ℕ+) :
    ∑' n : ℕ+, dirichletMatrix P n m = 1 := by
  rw [← Function.Injective.tsum_eq (fun _ _ h ↦ mul_right_cancel h) fun n hn ↦ by
    by_contra hnr; exact hn <| dite_eq_right fun hdvd ↦ hnr ⟨⟨(n : ℕ) / (m : ℕ),
      Nat.div_pos (Nat.le_of_dvd n.pos hdvd) m.pos⟩, PNat.eq (Nat.div_mul_cancel hdvd)⟩]
  refine (tsum_congr fun k ↦ ?_).trans (hasSum_pmf_toReal P).tsum_eq
  rw [dirichletMatrix_def, dite_eq_left (by rw [PNat.mul_coe]; exact dvd_mul_left _ _)]
  congr 2; exact PNat.eq (by simp [PNat.mul_coe, Nat.mul_div_cancel _ m.pos])

/-- Matrix-vector multiplication identity $P \star Q = \hat{P} Q$. -/
theorem dirichletConv_toReal_eq_matrix_mul (P Q : PMF ℕ+) (n : ℕ+) :
    (dirichletConv P Q n).toReal = ∑' m : ℕ+, dirichletMatrix P n m * (Q m).toReal := by
  rw [dirichletConv_comm, dirichletConv_apply_toReal,
    tsum_eq_sum (s := (n : ℕ).divisors.image Nat.toPNat') (fun m hm ↦ ?_), Finset.sum_image]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have h1 := Nat.pos_of_mem_divisors hd; have hdvd := (Nat.mem_divisors.mp hd).1
    rw [dirichletMatrix_def, dite_eq_left (by rwa [PNat.toPNat'_coe h1]), mul_comm]
    congr 3; exact PNat.eq (by simp [PNat.toPNat'_coe h1,
      PNat.toPNat'_coe (Nat.div_pos (Nat.le_of_dvd n.pos hdvd) h1)])
  · intro a ha b hb hab; simpa [PNat.toPNat'_coe (Nat.pos_of_mem_divisors ha),
      PNat.toPNat'_coe (Nat.pos_of_mem_divisors hb)] using congrArg PNat.val hab
  · by_cases hdvd : (m : ℕ) ∣ (n : ℕ)
    · exact (hm (Finset.mem_image.mpr
        ⟨(m : ℕ), Nat.mem_divisors.mpr ⟨hdvd, n.ne_zero⟩, PNat.coe_toPNat' m⟩)).elim
    · rw [dirichletMatrix_def, dite_eq_right hdvd, zero_mul]

private def initFinset (N : ℕ) : Finset ℕ+ :=
  (Finset.range N).map ⟨Nat.succPNat, Nat.succPNat_injective⟩
private theorem mem_initFinset {N : ℕ} {m : ℕ+} : m ∈ initFinset N ↔ (m : ℕ) ≤ N := by
  simp only [initFinset, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, hj, hjm⟩ ↦ by rw [← hjm]; exact hj,
    fun h ↦ ⟨(m : ℕ) - 1, by have := m.pos; omega, PNat.eq (by simp [Nat.sub_add_cancel m.pos])⟩⟩

/-- Truncated matrix product: for $n \le N$, $(P \star Q)(n) = \sum_{m=1}^N \hat{P}_{n,m} Q(m)$. -/
theorem dirichletConv_toReal_truncation (P Q : PMF ℕ+) (N : ℕ) (n : ℕ+) (hn : (n : ℕ) ≤ N) :
    (dirichletConv P Q n).toReal =
      ∑ j ∈ Finset.range N, dirichletMatrix P n j.succPNat * (Q j.succPNat).toReal := by
  rw [dirichletConv_toReal_eq_matrix_mul, tsum_eq_sum (s := initFinset N) (fun m hm ↦ ?_),
    initFinset, Finset.sum_map]; · rfl
  rw [dirichletMatrix_eq_zero_of_lt P
    (show (n : ℕ) < m from lt_of_le_of_lt hn (not_le.mp (mem_initFinset.not.mp hm))), zero_mul]

end DirichletConvolution

section EntropyAndLemma1

private theorem eq_pure_of_apply_eq_one {P : PMF ℕ+} {k : ℕ+} (hk : P k = 1) : P = PMF.pure k := by
  ext m; by_cases hmk : m = k
  · subst hmk; simp [hk]
  · simp [(P.apply_eq_zero_iff m).mpr (by simp [(P.apply_eq_one_iff k).mp hk, hmk]), hmk]

/-- A distribution on $\mathbb{N}^+$ is supported at one point if some index carries mass $1$. -/
def IsPointMass (P : PMF ℕ+) : Prop := ∃ k : ℕ+, P k = 1
/-- Being supported at one point is equivalent to being a Dirac mass `PMF.pure k`. -/
theorem isPointMass_iff_eq_pure (P : PMF ℕ+) : IsPointMass P ↔ ∃ k : ℕ+, P = PMF.pure k :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, eq_pure_of_apply_eq_one hk⟩, fun ⟨k, h⟩ ↦ h ▸ ⟨k, PMF.pure_apply_self k⟩⟩

/-- A Dirichlet convolution $P \star Q$ is a point mass iff both $P$ and $Q$ are point masses. -/
theorem isPointMass_dirichletConv_iff (P Q : PMF ℕ+) :
    IsPointMass (dirichletConv P Q) ↔ IsPointMass P ∧ IsPointMass Q := by
  refine ⟨fun h ↦ ?_, fun ⟨hP, hQ⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (isPointMass_iff_eq_pure _).mp h
    obtain ⟨a₀, ha₀⟩ := P.support_nonempty; obtain ⟨b₀, hb₀⟩ := Q.support_nonempty
    have hmem : ∀ a ∈ P.support, ∀ b ∈ Q.support, a * b = n := fun a ha b hb ↦ by
      have : a * b ∈ (dirichletConv P Q).support :=
        by rw [dirichletConv_def, PMF.support_map, PMF.support_prod]; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      simpa [hn] using this
    exact ⟨⟨a₀, (P.apply_eq_one_iff a₀).mpr (Set.ext fun a ↦ ⟨fun ha ↦ mul_right_cancel (b := b₀)
      ((hmem a ha b₀ hb₀).trans (hmem a₀ ha₀ b₀ hb₀).symm), fun h ↦ h ▸ ha₀⟩)⟩,
      ⟨b₀, (Q.apply_eq_one_iff b₀).mpr (Set.ext fun b ↦ ⟨fun hb ↦ mul_left_cancel (a := a₀)
      ((hmem a₀ ha₀ b hb).trans (hmem a₀ ha₀ b₀ hb₀).symm), fun h ↦ h ▸ hb₀⟩)⟩⟩
  · obtain ⟨a, rfl⟩ := (isPointMass_iff_eq_pure P).mp hP
    obtain ⟨b, rfl⟩ := (isPointMass_iff_eq_pure Q).mp hQ
    exact ⟨a * b, by rw [dirichletConv_pure_left, PMF.pure_map, PMF.pure_apply_self]⟩

/-- Real-valued Shannon entropy $E(P) = (\mathrm{pmfShannonEntropy}\; P).\mathrm{toReal}$. -/
noncomputable def shannonEntropyReal (P : PMF ℕ+) : ℝ := (pmfShannonEntropy P).toReal
/-- Definitional unfolding of `shannonEntropyReal`. -/
theorem shannonEntropyReal_def (P : PMF ℕ+) :
    shannonEntropyReal P = (pmfShannonEntropy P).toReal := rfl

private theorem negMulLog_cross_nonneg (P : PMF ℕ+) {y : ℝ≥0∞} (hy : y ≤ 1) (k : ℕ+) :
    0 ≤ -(P k).toReal * Real.log y.toReal := by
  nlinarith [ENNReal.toReal_nonneg (a := P k), Real.log_nonpos ENNReal.toReal_nonneg
    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hy)]
private theorem ofReal_negMulLog_eq {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    ENNReal.ofReal (-a.toReal * Real.log a.toReal) = a * ENNReal.ofReal (-Real.log a.toReal) := by
  rw [show -a.toReal * Real.log a.toReal = a.toReal * (-Real.log a.toReal) by ring,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha]

/-- Finiteness of `pmfShannonEntropy P` iff `Real.negMulLog (P k).toReal` is summable. -/
theorem pmfShannonEntropy_ne_top_iff_summable (P : PMF ℕ+) :
    pmfShannonEntropy P ≠ ⊤ ↔ Summable fun k : ℕ+ ↦ Real.negMulLog (P k).toReal := by
  rw [pmfShannonEntropy_def]
  exact ⟨fun hne ↦ (ENNReal.summable_toReal hne).congr fun k ↦
      ENNReal.toReal_ofReal (negMulLog_cross_nonneg P (P.coe_le_one k) k),
    fun hs ↦ (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ negMulLog_cross_nonneg P (P.coe_le_one k) k)
      hs).symm ▸ ENNReal.ofReal_ne_top⟩

/-- Series representation of finite Shannon entropy: $E(P) = \sum_k \mathrm{negMulLog}(p_k)$. -/
theorem shannonEntropy_eq_tsum_negMulLog {P : PMF ℕ+} (hP : pmfShannonEntropy P ≠ ⊤) :
    shannonEntropyReal P = ∑' k : ℕ+, Real.negMulLog (P k).toReal := by
  have hnn := fun k ↦ negMulLog_cross_nonneg P (P.coe_le_one k) k
  rw [shannonEntropyReal_def, pmfShannonEntropy_def, ← ENNReal.ofReal_tsum_of_nonneg hnn
    ((pmfShannonEntropy_ne_top_iff_summable P).mp hP), ENNReal.toReal_ofReal (tsum_nonneg hnn)]; rfl

private theorem gibbs_term {P : PMF ℕ+} {x : ℕ+ → ℝ} (hx_nn : ∀ k, 0 ≤ x k)
    (hx_pos : ∀ k, P k ≠ 0 → 0 < x k) (k : ℕ+) :
    (-(P k).toReal * Real.log (P k).toReal + (P k).toReal ≤
      -(P k).toReal * Real.log (x k) + x k) ∧
    (x k ≠ (P k).toReal → -(P k).toReal * Real.log (P k).toReal + (P k).toReal <
      -(P k).toReal * Real.log (x k) + x k) := by
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P k)) with hp | hp'
  · rw [← hp]; exact ⟨by simp [hx_nn k], fun h ↦ by simpa using lt_of_le_of_ne (hx_nn k) h.symm⟩
  · have hx' := hx_pos k fun h0 ↦ by simp [h0] at hp'
    refine ⟨?_, fun hne ↦ ?_⟩
    · have hm := mul_le_mul_of_nonneg_left (Real.log_div hx'.ne' hp'.ne' ▸
        Real.log_le_sub_one_of_pos (div_pos hx' hp')) hp'.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp'.ne', mul_one] at hm; linarith
    · have hm := mul_lt_mul_of_pos_left (Real.log_div hx'.ne' hp'.ne' ▸
        Real.log_lt_sub_one_of_pos (div_pos hx' hp')
          fun h ↦ hne ((div_eq_one_iff_eq hp'.ne').mp h)) hp'
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp'.ne', mul_one] at hm; linarith
private theorem gibbs_inequality_ennreal (P : PMF ℕ+) (x : ℕ+ → ℝ≥0∞)
    (hx_le : ∑' k : ℕ+, x k ≤ 1) (hx_pos : ∀ k : ℕ+, P k ≠ 0 → x k ≠ 0) :
    pmfShannonEntropy P ≤ ∑' k : ℕ+, ENNReal.ofReal (-(P k).toReal * Real.log (x k).toReal) := by
  have hx_le1 : ∀ k, x k ≤ 1 := fun k ↦ (le_tsum x k).trans hx_le
  have hx_top : ∀ k, x k ≠ ⊤ := fun k ↦ ((hx_le1 k).trans_lt ENNReal.one_lt_top).ne
  refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp ?_
  calc pmfShannonEntropy P + 1
      = ∑' k, ENNReal.ofReal (-(P k).toReal * Real.log (P k).toReal + (P k).toReal) := by
        rw [pmfShannonEntropy_def, ← P.tsum_coe, ← tsum_add]; exact tsum_congr fun k ↦ by
          rw [ENNReal.ofReal_add (negMulLog_cross_nonneg P (P.coe_le_one k) k)
            ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (P.apply_ne_top k)]
    _ ≤ ∑' k, ENNReal.ofReal (-(P k).toReal * Real.log (x k).toReal + (x k).toReal) :=
        tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (gibbs_term (fun _ ↦ ENNReal.toReal_nonneg)
          (fun j hj ↦ ENNReal.toReal_pos (hx_pos j hj) (hx_top j)) k).1
    _ = (∑' k, ENNReal.ofReal (-(P k).toReal * Real.log (x k).toReal)) + ∑' k, x k := by
        rw [← tsum_add]; exact tsum_congr fun k ↦ by
          rw [ENNReal.ofReal_add (negMulLog_cross_nonneg P (hx_le1 k) k) ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (hx_top k)]
    _ ≤ _ := add_le_add_right hx_le _
private theorem gibbs_summable_lhs (P : PMF ℕ+) (x : ℕ+ → ℝ) (hx_nn : ∀ k, 0 ≤ x k)
    (hx_sum : Summable x) (hx_pos : ∀ k, P k ≠ 0 → 0 < x k)
    (hsum_rhs : Summable fun k ↦ -(P k).toReal * Real.log (x k)) :
    Summable fun k : ℕ+ ↦ -(P k).toReal * Real.log (P k).toReal :=
  Summable.of_nonneg_of_le (fun k ↦ negMulLog_cross_nonneg P (P.coe_le_one k) k)
    (fun k ↦ by linarith [(gibbs_term hx_nn hx_pos k).1, ENNReal.toReal_nonneg (a := P k)])
    (hsum_rhs.add hx_sum)

/-- Gibbs' inequality: $-\sum_k p_k \log p_k \le -\sum_k p_k \log x_k$. -/
theorem gibbs_inequality (P : PMF ℕ+) (x : ℕ+ → ℝ)
    (hx_nn : ∀ k, 0 ≤ x k) (hx_sum : Summable x) (hx_le : ∑' k, x k ≤ 1)
    (hx_pos : ∀ k, P k ≠ 0 → 0 < x k)
    (hsum_rhs : Summable fun k ↦ -(P k).toReal * Real.log (x k)) :
    ∑' k : ℕ+, -(P k).toReal * Real.log (P k).toReal ≤
      ∑' k : ℕ+, -(P k).toReal * Real.log (x k) := by
  have hp := (hasSum_pmf_toReal P).summable
  have hl := gibbs_summable_lhs P x hx_nn hx_sum hx_pos hsum_rhs
  have hle := Summable.tsum_le_tsum (fun k ↦ (gibbs_term hx_nn hx_pos k).1)
    (hl.add hp) (hsum_rhs.add hx_sum)
  rw [hl.tsum_add hp, hsum_rhs.tsum_add hx_sum, (hasSum_pmf_toReal P).tsum_eq] at hle; linarith

/-- Equality case of Gibbs' inequality: equality iff $x_k = p_k$. -/
theorem gibbs_inequality_eq_iff (P : PMF ℕ+) (x : ℕ+ → ℝ)
    (hx_nn : ∀ k, 0 ≤ x k) (hx_sum : Summable x) (hx_le : ∑' k, x k ≤ 1)
    (hx_pos : ∀ k, P k ≠ 0 → 0 < x k)
    (hsum_rhs : Summable fun k ↦ -(P k).toReal * Real.log (x k)) :
    (∑' k : ℕ+, -(P k).toReal * Real.log (P k).toReal) =
        (∑' k : ℕ+, -(P k).toReal * Real.log (x k)) ↔
      ∀ k : ℕ+, x k = (P k).toReal := by
  refine ⟨fun heq k ↦ ?_, fun h ↦ tsum_congr fun k ↦ by rw [h k]⟩
  have hp := (hasSum_pmf_toReal P).summable
  have hl := gibbs_summable_lhs P x hx_nn hx_sum hx_pos hsum_rhs
  have hsub := (hsum_rhs.add hx_sum).tsum_sub (hl.add hp)
  rw [hsum_rhs.tsum_add hx_sum, hl.tsum_add hp, (hasSum_pmf_toReal P).tsum_eq] at hsub
  by_contra hne
  linarith [lt_of_lt_of_le (sub_pos.mpr ((gibbs_term hx_nn hx_pos k).2 hne))
    (((hsum_rhs.add hx_sum).sub (hl.add hp)).le_tsum k fun j _ ↦
      sub_nonneg.mpr (gibbs_term hx_nn hx_pos j).1)]

private theorem pmfShannonEntropy_map_le {X Y : Type*} (f : X → Y) (p : PMF X) :
    pmfShannonEntropy (p.map f) ≤ pmfShannonEntropy p := by
  classical
  let g : Y → X → ℝ≥0∞ :=
    fun y x ↦ if y = f x then ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) else 0
  rw [pmfShannonEntropy_def, pmfShannonEntropy_def]
  refine (tsum_le_tsum fun y ↦ (?_ : _ ≤ ∑' x, g y x)).trans_eq <|
    tsum_comm.trans <| tsum_congr fun x ↦ tsum_ite_eq (f x) _
  by_cases hy : (p.map f) y = 0; · simp [hy]
  rw [ofReal_negMulLog_eq ((p.map f).apply_ne_top y)]
  conv_lhs => arg 1; rw [PMF.map_apply]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x ↦ ?_; dsimp only [g]; split_ifs with hfx
  · by_cases hx : p x = 0; · simp [hx]
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    have hlog := Real.log_le_log (ENNReal.toReal_pos hx (p.apply_ne_top x))
      (ENNReal.toReal_mono ((p.map f).apply_ne_top y) (PMF.map_apply f p y ▸
        (by simpa [hfx] using le_tsum (fun a ↦ if y = f a then p a else 0) x)))
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    nlinarith [ENNReal.toReal_nonneg (a := p x)]
  · simp
private theorem pmfShannonEntropy_map_of_injective {X Y : Type*} {f : X → Y}
    (hf : Function.Injective f) (p : PMF X) :
    pmfShannonEntropy (p.map f) = pmfShannonEntropy p := by
  classical
  have h0 : ∀ y ∉ Set.range f, (p.map f) y = 0 := fun y hy ↦ (PMF.map_apply f p y).trans <|
    (tsum_congr fun x ↦ ite_eq_right fun h ↦ hy ⟨x, h.symm⟩).trans tsum_zero
  rw [pmfShannonEntropy_def, pmfShannonEntropy_def, ← hf.tsum_eq
    fun y hy ↦ by_contra fun hnr ↦ hy (by simp [h0 y hnr])]
  exact tsum_congr fun x ↦ by rw [show (p.map f) (f x) = p x by
    rw [PMF.map_apply, tsum_eq_single x fun x' hx' ↦ ite_eq_right fun h ↦ hx' (hf h.symm)]; simp]

/-- Subadditivity of discrete Shannon entropy: $H(P \star Q) \le H(P) + H(Q)$. -/
theorem pmfShannonEntropy_dirichletConv_le_add (P Q : PMF ℕ+) :
    pmfShannonEntropy (dirichletConv P Q) ≤ pmfShannonEntropy P + pmfShannonEntropy Q :=
  (pmfShannonEntropy_map_le _ (P.prod Q)).trans_eq (by simpa using pmfRenyiEntropy_prod 1 P Q)
/-- Dirichlet convolution preserves finite Shannon entropy. -/
theorem pmfShannonEntropy_dirichletConv_ne_top {P Q : PMF ℕ+}
    (hP : pmfShannonEntropy P ≠ ⊤) (hQ : pmfShannonEntropy Q ≠ ⊤) :
    pmfShannonEntropy (dirichletConv P Q) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hP, hQ⟩) (pmfShannonEntropy_dirichletConv_le_add P Q)

private theorem dirichletConv_apply_ge_mul (P Q : PMF ℕ+) (k j : ℕ+) :
    Q k * P j ≤ dirichletConv P Q (k * j) := by
  rw [dirichletConv_comm, dirichletConv_apply_eq_tsum]
  simpa using le_tsum (fun z : ℕ+ × ℕ+ ↦ if z.1 * z.2 = k * j then Q z.1 * P z.2 else 0) (k, j)
private theorem pmfShannonEntropy_dirichletConv_decomp (P Q : PMF ℕ+) :
    pmfShannonEntropy (dirichletConv P Q) = ∑' k : ℕ+, Q k * ∑' j : ℕ+,
      ENNReal.ofReal (-(P j).toReal * Real.log (dirichletConv P Q (k * j)).toReal) := by
  let R := dirichletConv P Q
  have hterm : ∀ n, ENNReal.ofReal (-(R n).toReal * Real.log (R n).toReal) = ∑' k, ∑' j,
      if k * j = n then Q k * ENNReal.ofReal (-(P j).toReal * Real.log (R (k * j)).toReal) else 0 :=
    fun n ↦ by
      by_cases hRn : R n = 0
      · symm; simp only [hRn, ENNReal.toReal_zero, neg_zero, zero_mul, ENNReal.ofReal_zero]
        refine (tsum_congr fun k ↦ (tsum_congr fun j ↦ ?_).trans tsum_zero).trans tsum_zero
        split_ifs with hkj
        · rcases mul_eq_zero.mp (nonpos_iff_eq_zero.mp
            (hRn ▸ hkj ▸ dirichletConv_apply_ge_mul P Q k j)) with h | h <;> simp [h]
        · rfl
      · rw [ofReal_negMulLog_eq (R.apply_ne_top n)]
        conv_lhs => arg 1; rw [show R n = dirichletConv Q P n by rw [dirichletConv_comm],
          dirichletConv_apply_eq_tsum, tsum_prod']
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun k ↦ ENNReal.tsum_mul_right.symm.trans (tsum_congr fun j ↦ ?_)
        split_ifs with hkj
        · rw [hkj, mul_assoc, show -(P j).toReal * Real.log (R n).toReal =
            (P j).toReal * (-Real.log (R n).toReal) by ring,
            ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (P.apply_ne_top j)]
        · simp
  refine ((pmfShannonEntropy_def R).trans (tsum_congr hterm)).trans <|
    (tsum_comm.trans (tsum_congr fun _ ↦ tsum_comm)).trans (tsum_congr fun k ↦ ?_)
  rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun j ↦ tsum_ite_eq' (k * j) _
private theorem tsum_dirichletConv_mul_le_one (P Q : PMF ℕ+) (k : ℕ+) :
    ∑' j : ℕ+, dirichletConv P Q (k * j) ≤ 1 := by
  classical
  have h1 := Function.Injective.tsum_eq (fun _ _ h ↦ mul_left_cancel h)
    (f := fun n ↦ if n ∈ Set.range (k * ·) then dirichletConv P Q n else 0)
    fun _ hn ↦ by by_contra hnr; exact hn (ite_eq_right hnr)
  simp only [Set.mem_range, exists_apply_eq_apply, ↓reduceIte] at h1
  rw [h1]; exact (tsum_le_tsum fun _ ↦ by split_ifs <;> simp).trans_eq (dirichletConv P Q).tsum_coe
private theorem pmfShannonEntropy_le_dirichletConv_left (P Q : PMF ℕ+) :
    pmfShannonEntropy P ≤ pmfShannonEntropy (dirichletConv P Q) := by
  rw [pmfShannonEntropy_dirichletConv_decomp P Q, show pmfShannonEntropy P =
    ∑' k, Q k * pmfShannonEntropy P by rw [ENNReal.tsum_mul_right, Q.tsum_coe, one_mul]]
  refine tsum_le_tsum fun k ↦ ?_; by_cases hQk : Q k = 0; · simp [hQk]
  exact mul_le_mul_of_nonneg_left (gibbs_inequality_ennreal P (fun j ↦ dirichletConv P Q (k * j))
    (tsum_dirichletConv_mul_le_one P Q k) fun j hPj ↦ ne_of_gt (lt_of_lt_of_le
      (ENNReal.mul_pos hQk hPj) (dirichletConv_apply_ge_mul P Q k j))) zero_le

/-- Entropy monotonicity (Lemma 1): $H(P \star Q) \ge \max\{H(P), H(Q)\}$. -/
theorem pmfShannonEntropy_dirichletConv_ge_max (P Q : PMF ℕ+) :
    max (pmfShannonEntropy P) (pmfShannonEntropy Q) ≤ pmfShannonEntropy (dirichletConv P Q) :=
  max_le (pmfShannonEntropy_le_dirichletConv_left P Q)
    (by rw [dirichletConv_comm]; exact pmfShannonEntropy_le_dirichletConv_left Q P)

private theorem min_support_exists (P : PMF ℕ+) :
    ∃ m : ℕ+, m ∈ P.support ∧ ∀ x ∈ P.support, m ≤ x := by
  classical
  have hex : ∃ n : ℕ, ∃ h : 0 < n, (⟨n, h⟩ : ℕ+) ∈ P.support :=
    let ⟨a, ha⟩ := P.support_nonempty; ⟨a, a.pos, ha⟩
  exact ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2,
    fun x hx ↦ Nat.find_min' hex ⟨x.pos, hx⟩⟩
private theorem pnat_mul_eq_of_le {a b a₀ b₀ : ℕ+}
    (ha : a₀ ≤ a) (hb : b₀ ≤ b) (h : a * b = a₀ * b₀) : a = a₀ ∧ b = b₀ := by
  have hm : (a : ℕ) * b = a₀ * b₀ := by simpa [PNat.mul_coe] using congrArg PNat.val h
  have ha' : (a₀ : ℕ) ≤ a := ha; have hb' : (b₀ : ℕ) ≤ b := hb
  exact ⟨PNat.eq (by nlinarith [a₀.pos, b₀.pos]), PNat.eq (by nlinarith [a₀.pos, b₀.pos])⟩
private theorem dirichletConv_apply_min_support (P Q : PMF ℕ+) {a₀ b₀ : ℕ+}
    (ha₀ : ∀ a ∈ P.support, a₀ ≤ a) (hb₀ : ∀ b ∈ Q.support, b₀ ≤ b) :
    dirichletConv P Q (a₀ * b₀) = P a₀ * Q b₀ := by
  rw [dirichletConv_apply_eq_tsum, tsum_eq_single (a₀, b₀)]; · simp
  rintro ⟨a, b⟩ hne; split_ifs with hmul
  · by_cases ha : P a = 0; · simp [ha]
    by_cases hb : Q b = 0; · simp [hb]
    exact (hne <| Prod.ext_iff.mpr (pnat_mul_eq_of_le (ha₀ a ha) (hb₀ b hb) hmul)).elim
  · rfl
private theorem isPointMass_of_pmfShannonEntropy_dirichletConv_eq_left {P Q : PMF ℕ+}
    (hP : pmfShannonEntropy P ≠ ⊤)
    (heq : pmfShannonEntropy (dirichletConv P Q) = pmfShannonEntropy P) : IsPointMass Q := by
  let R := dirichletConv P Q
  let A : ℕ+ → ℝ≥0∞ := fun k ↦
    ∑' j : ℕ+, ENNReal.ofReal (-(P j).toReal * Real.log (R (k * j)).toReal)
  have hA_ge : ∀ k, Q k ≠ 0 → pmfShannonEntropy P ≤ A k := fun k hQk ↦
    gibbs_inequality_ennreal P (fun j ↦ R (k * j)) (tsum_dirichletConv_mul_le_one P Q k)
      fun j hPj ↦ ne_of_gt (lt_of_lt_of_le (ENNReal.mul_pos hQk hPj)
        (dirichletConv_apply_ge_mul P Q k j))
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := min_support_exists P
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := min_support_exists Q
  have hAk₀ : A k₀ = pmfShannonEntropy P := by
    refine le_antisymm (by_contra fun hlt ↦ ?_) (hA_ge k₀ hk₀_mem)
    have hE : pmfShannonEntropy P = ∑' m, Q m * pmfShannonEntropy P := by
      rw [ENNReal.tsum_mul_right, Q.tsum_coe, one_mul]
    have hstrict := ENNReal.tsum_lt_tsum (f := fun m : ℕ+ ↦ Q m * pmfShannonEntropy P)
      (g := fun m : ℕ+ ↦ Q m * A m) (i := k₀) (hE ▸ hP)
      (fun m ↦ by by_cases hQm : Q m = 0; · simp [hQm]
                  exact mul_le_mul_of_nonneg_left (hA_ge m hQm) zero_le)
      (by rw [mul_comm (Q k₀), mul_comm (Q k₀)]
          exact ENNReal.mul_lt_mul_left hk₀_mem (Q.apply_ne_top k₀) (lt_of_not_ge hlt))
    rw [← hE, ← pmfShannonEntropy_dirichletConv_decomp P Q] at hstrict; exact hstrict.ne heq.symm
  have hnn := fun j ↦ negMulLog_cross_nonneg P (R.coe_le_one (k₀ * j)) j
  have hsum_rhs : Summable fun j ↦ -(P j).toReal * Real.log (R (k₀ * j)).toReal :=
    (ENNReal.summable_toReal (show A k₀ ≠ ⊤ from hAk₀ ▸ hP)).congr fun j ↦
      ENNReal.toReal_ofReal (hnn j)
  have hreal_eq : (∑' j, -(P j).toReal * Real.log (P j).toReal) =
      ∑' j, -(P j).toReal * Real.log (R (k₀ * j)).toReal := by
    rw [show (∑' j, -(P j).toReal * Real.log (P j).toReal) = (A k₀).toReal by
      rw [hAk₀, ← shannonEntropyReal_def, shannonEntropy_eq_tsum_negMulLog hP]; rfl]
    rw [show A k₀ = ENNReal.ofReal (∑' j, -(P j).toReal * Real.log (R (k₀ * j)).toReal)
      from (ENNReal.ofReal_tsum_of_nonneg hnn hsum_rhs).symm,
      ENNReal.toReal_ofReal (tsum_nonneg hnn)]
  have hR_eq : R (k₀ * j₀) = P j₀ :=
    (ENNReal.toReal_eq_toReal_iff' (R.apply_ne_top _) (P.apply_ne_top _)).mp <|
      (gibbs_inequality_eq_iff P (fun j ↦ (R (k₀ * j)).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
        (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
          (tsum_dirichletConv_mul_le_one P Q k₀)))
        (by rw [← ENNReal.tsum_toReal_eq fun j ↦ R.apply_ne_top (k₀ * j)]
            exact (ENNReal.toReal_mono ENNReal.one_ne_top
              (tsum_dirichletConv_mul_le_one P Q k₀)).trans_eq ENNReal.toReal_one)
        (fun j hPj ↦ ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (ENNReal.mul_pos hk₀_mem hPj)
          (dirichletConv_apply_ge_mul P Q k₀ j))) (R.apply_ne_top _)) hsum_rhs).mp hreal_eq j₀
  exact ⟨k₀, (ENNReal.mul_right_inj hj₀_mem (P.apply_ne_top j₀)).mp (by
    rw [← dirichletConv_apply_min_support P Q hj₀_min hk₀_min, ← mul_comm k₀ j₀, hR_eq, mul_one])⟩

/-- Equality characterization for Lemma 1: for finite-entropy
distributions, $H(P \star Q) = \max\{H(P), H(Q)\}$ iff $P$ or $Q$ is a point mass. -/
theorem pmfShannonEntropy_dirichletConv_eq_max_iff (P Q : PMF ℕ+)
    (hP : pmfShannonEntropy P ≠ ⊤) (hQ : pmfShannonEntropy Q ≠ ⊤) :
    pmfShannonEntropy (dirichletConv P Q) = max (pmfShannonEntropy P) (pmfShannonEntropy Q) ↔
      IsPointMass P ∨ IsPointMass Q := by
  have hpure : ∀ (B : PMF ℕ+) (k : ℕ+), pmfShannonEntropy (dirichletConv (PMF.pure k) B) =
      pmfShannonEntropy B := fun B k ↦ by
    rw [dirichletConv_pure_left, pmfShannonEntropy_map_of_injective (fun _ _ ↦ mul_left_cancel)]
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · rcases le_total (pmfShannonEntropy P) (pmfShannonEntropy Q) with hle | hle
    · exact Or.inl (isPointMass_of_pmfShannonEntropy_dirichletConv_eq_left hQ
        (by rwa [max_eq_right hle, dirichletConv_comm] at heq))
    · exact Or.inr (isPointMass_of_pmfShannonEntropy_dirichletConv_eq_left hP
        (by rwa [max_eq_left hle] at heq))
  · rcases h with hPm | hQm
    · obtain ⟨k, rfl⟩ := (isPointMass_iff_eq_pure P).mp hPm
      rw [hpure, pmfShannonEntropy_pure, max_eq_right zero_le]
    · obtain ⟨k, rfl⟩ := (isPointMass_iff_eq_pure Q).mp hQm
      rw [dirichletConv_comm, hpure, pmfShannonEntropy_pure, max_eq_left zero_le]

/-- Real-valued entropy monotonicity under Dirichlet convolution (Lemma 1). -/
theorem shannonEntropyReal_dirichletConv_ge_max (P Q : PMF ℕ+)
    (hP : pmfShannonEntropy P ≠ ⊤) (hQ : pmfShannonEntropy Q ≠ ⊤) :
    max (shannonEntropyReal P) (shannonEntropyReal Q) ≤ shannonEntropyReal (dirichletConv P Q) :=
  have hPQ := pmfShannonEntropy_dirichletConv_ne_top hP hQ
  max_le (ENNReal.toReal_mono hPQ ((le_max_left _ _).trans
      (pmfShannonEntropy_dirichletConv_ge_max P Q)))
    (ENNReal.toReal_mono hPQ ((le_max_right _ _).trans
      (pmfShannonEntropy_dirichletConv_ge_max P Q)))

/-- Real-valued equality characterization for Lemma 1. -/
theorem shannonEntropyReal_dirichletConv_eq_max_iff (P Q : PMF ℕ+)
    (hP : pmfShannonEntropy P ≠ ⊤) (hQ : pmfShannonEntropy Q ≠ ⊤) :
    shannonEntropyReal (dirichletConv P Q) = max (shannonEntropyReal P) (shannonEntropyReal Q) ↔
      IsPointMass P ∨ IsPointMass Q := by
  have hPQ := pmfShannonEntropy_dirichletConv_ne_top hP hQ
  rw [← pmfShannonEntropy_dirichletConv_eq_max_iff P Q hP hQ]; simp only [shannonEntropyReal_def]
  rcases le_total (pmfShannonEntropy P) (pmfShannonEntropy Q) with hle | hle
  · rw [max_eq_right hle, max_eq_right (ENNReal.toReal_mono hQ hle)]
    exact ENNReal.toReal_eq_toReal_iff' hPQ hQ
  · rw [max_eq_left hle, max_eq_left (ENNReal.toReal_mono hP hle)]
    exact ENNReal.toReal_eq_toReal_iff' hPQ hP

end EntropyAndLemma1

section DiscreteMarkovProcess

/-- Discrete Dirichlet Markov process: $P^{(0)} = \delta_1$, $P^{(k+1)} = P \star P^{(k)}$. -/
noncomputable def discreteIterate (P : PMF ℕ+) : ℕ → PMF ℕ+
  | 0 => PMF.pure 1
  | k + 1 => dirichletConv P (discreteIterate P k)
/-- Zeroth iterate: $P^{(0)} = \delta_1$. -/
@[simp] theorem discreteIterate_zero (P : PMF ℕ+) : discreteIterate P 0 = PMF.pure 1 := rfl
/-- First iterate: $P^{(1)} = P$. -/
@[simp] theorem discreteIterate_one (P : PMF ℕ+) : discreteIterate P 1 = P :=
  dirichletConv_pure_one_right P
/-- Recurrence relation $P^{(k+1)} = P \star P^{(k)}$. -/
theorem discreteIterate_succ (P : PMF ℕ+) (k : ℕ) :
    discreteIterate P (k + 1) = dirichletConv P (discreteIterate P k) := rfl
/-- Semigroup law for the discrete Dirichlet Markov process: $P^{(j+k)} = P^{(j)} \star P^{(k)}$. -/
theorem discreteIterate_add (P : PMF ℕ+) (j k : ℕ) :
    discreteIterate P (j + k) = dirichletConv (discreteIterate P j) (discreteIterate P k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add, discreteIterate_succ, ih, discreteIterate_succ, dirichletConv_assoc]

/-- Unique stationary point of the discrete process: $P \star P = P \iff P = \delta_1$. -/
theorem dirichletConv_self_eq_iff (P : PMF ℕ+) : dirichletConv P P = P ↔ P = PMF.pure 1 := by
  refine ⟨fun heq ↦ eq_pure_of_apply_eq_one ?_, fun h ↦ h ▸ dirichletConv_pure_one_left _⟩
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := min_support_exists P
  refine (ENNReal.mul_right_inj hm₀_mem (P.apply_ne_top m₀)).mp ?_
  have h1 := dirichletConv_apply_min_support P P (a₀ := 1) (b₀ := m₀) (fun a _ ↦ a.pos) hm₀_min
  rw [one_mul, heq] at h1; rw [mul_comm, ← h1, mul_one]

/-- Every iterate $P^{(k)}$ of a finite-entropy distribution has finite Shannon entropy. -/
theorem pmfShannonEntropy_discreteIterate_ne_top {P : PMF ℕ+}
    (hP : pmfShannonEntropy P ≠ ⊤) (k : ℕ) : pmfShannonEntropy (discreteIterate P k) ≠ ⊤ := by
  induction k with
  | zero => simp
  | succ _ ih => exact pmfShannonEntropy_dirichletConv_ne_top hP ih

/-- When $P$ is not a point mass and has finite entropy, $E(P^{(k)})$ is strictly increasing. -/
theorem shannonEntropyReal_discreteIterate_strictMono {P : PMF ℕ+}
    (hP_nm : ¬ IsPointMass P) (hP : pmfShannonEntropy P ≠ ⊤) :
    StrictMono fun k : ℕ ↦ shannonEntropyReal (discreteIterate P k) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  cases k with
  | zero =>
    rw [discreteIterate_zero, discreteIterate_one, shannonEntropyReal_def, pmfShannonEntropy_pure,
      ENNReal.toReal_zero]
    exact ENNReal.toReal_pos (fun h0 ↦ hP_nm <| (isPointMass_iff_eq_pure P).mpr
      ((pmfRenyiEntropy_eq_zero_iff 1 P).mp (by simpa using h0))) hP
  | succ k =>
    have hPk := pmfShannonEntropy_discreteIterate_ne_top hP (k + 1)
    have hne : shannonEntropyReal (dirichletConv P (discreteIterate P (k + 1))) ≠
        max (shannonEntropyReal P) (shannonEntropyReal (discreteIterate P (k + 1))) := fun heq ↦
      ((shannonEntropyReal_dirichletConv_eq_max_iff P _ hP hPk).mp heq).elim hP_nm
        fun hm ↦ hP_nm ((isPointMass_dirichletConv_iff P (discreteIterate P k)).mp hm).1
    exact (le_max_right _ _).trans_lt (lt_of_le_of_ne
      (shannonEntropyReal_dirichletConv_ge_max P _ hP hPk) hne.symm)

/-- Finite truncation: for $n \le N$, $p_n^{(k+1)}$ depends only on the
first $N$ entries of $P$ and $P^{(k)}$. -/
theorem discreteIterate_truncation (P : PMF ℕ+) (k N : ℕ) (n : ℕ+) (hn : (n : ℕ) ≤ N) :
    (discreteIterate P (k + 1) n).toReal = ∑ j ∈ Finset.range N,
      dirichletMatrix P n j.succPNat * (discreteIterate P k j.succPNat).toReal :=
  dirichletConv_toReal_truncation P (discreteIterate P k) N n hn

/-- Partial sum $S_N(P) = \sum_{n=1}^N P(n)$ of the first $N$ probabilities. -/
noncomputable def partialSum (P : PMF ℕ+) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, (P j.succPNat).toReal
/-- Definitional unfolding of `partialSum`. -/
theorem partialSum_def (P : PMF ℕ+) (N : ℕ) :
    partialSum P N = ∑ j ∈ Finset.range N, (P j.succPNat).toReal := rfl
/-- Empty partial sum: $S_0(P) = 0$. -/
@[simp] theorem partialSum_zero (P : PMF ℕ+) : partialSum P 0 = 0 := by simp [partialSum_def]
/-- Inductive step for partial sums: $S_{N+1}(P) = S_N(P) + P(N+1)$. -/
theorem partialSum_succ (P : PMF ℕ+) (N : ℕ) :
    partialSum P (N + 1) = partialSum P N + (P N.succPNat).toReal := Finset.sum_range_succ _ N
/-- Every partial sum $S_N(P)$ is nonnegative. -/
theorem partialSum_nonneg (P : PMF ℕ+) (N : ℕ) : 0 ≤ partialSum P N :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
private theorem partialSum_eq_sum_initFinset (P : PMF ℕ+) (N : ℕ) :
    partialSum P N = ∑ n ∈ initFinset N, (P n).toReal := by
  rw [initFinset, Finset.sum_map, partialSum_def]; rfl
/-- Every partial sum $S_N(P)$ is at most $1$. -/
theorem partialSum_le_one (P : PMF ℕ+) (N : ℕ) : partialSum P N ≤ 1 := by
  rw [partialSum_eq_sum_initFinset, ← (hasSum_pmf_toReal P).tsum_eq]
  exact (hasSum_pmf_toReal P).summable.sum_le_tsum (initFinset N) fun _ _ ↦ ENNReal.toReal_nonneg

/-- Submultiplicativity of partial sums: $S_N(P \star Q) \le S_N(P)\, S_N(Q)$. -/
theorem partialSum_dirichletConv_le (P Q : PMF ℕ+) (N : ℕ) :
    partialSum (dirichletConv P Q) N ≤ partialSum P N * partialSum Q N := by
  have hS : ∀ R : PMF ℕ+, partialSum R N = (∑ n ∈ initFinset N, R n).toReal := fun R ↦ by
    rw [ENNReal.toReal_sum fun _ _ ↦ R.apply_ne_top _, partialSum_eq_sum_initFinset]
  have hsub : (fun z : ℕ+ × ℕ+ ↦ z.1 * z.2) ⁻¹' (initFinset N : Set ℕ+) ⊆
      ((initFinset N ×ˢ initFinset N : Finset _) : Set _) := by
    rintro ⟨a, b⟩ hab; rw [Set.mem_preimage, Finset.mem_coe, mem_initFinset, PNat.mul_coe] at hab
    simp only [Finset.mem_coe, Finset.mem_product, mem_initFinset]
    exact ⟨(Nat.le_mul_of_pos_right _ b.pos).trans hab, (Nat.le_mul_of_pos_left _ a.pos).trans hab⟩
  have hle : ∑ n ∈ initFinset N, dirichletConv P Q n ≤
      (∑ a ∈ initFinset N, P a) * ∑ b ∈ initFinset N, Q b := by
    rw [← PMF.toOuterMeasure_apply_finset, dirichletConv_def, PMF.toOuterMeasure_map_apply]
    refine ((P.prod Q).toOuterMeasure.mono hsub).trans_eq ?_
    change (P.prod Q).toOuterMeasure ((initFinset N ×ˢ initFinset N : Finset _) : Set _) = _
    rw [PMF.toOuterMeasure_apply_finset, Finset.sum_product, Finset.sum_mul_sum]; rfl
  rw [hS, hS, hS, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦ P.apply_ne_top _)
    (ENNReal.sum_ne_top.mpr fun _ _ ↦ Q.apply_ne_top _)) hle

/-- Geometric decay bound: $S_N^{(k)} \le (S_N)^k$. -/
theorem partialSum_discreteIterate_le (P : PMF ℕ+) (N k : ℕ) :
    partialSum (discreteIterate P k) N ≤ (partialSum P N) ^ k := by
  induction k with
  | zero => exact (partialSum_le_one (PMF.pure 1) N).trans_eq (pow_zero _).symm
  | succ k ih =>
    exact (partialSum_dirichletConv_le P (discreteIterate P k) N).trans
      ((mul_le_mul_of_nonneg_left ih (partialSum_nonneg P N)).trans_eq (pow_succ' _ k).symm)

/-- Whenever $S_N(P) < 1$, $S_N(P^{(k)}) \to 0$ as $k \to \infty$. -/
theorem tendsto_partialSum_discreteIterate_zero (P : PMF ℕ+) (N : ℕ) (h : partialSum P N < 1) :
    Tendsto (fun k : ℕ ↦ partialSum (discreteIterate P k) N) atTop (nhds 0) :=
  squeeze_zero (fun k ↦ partialSum_nonneg (discreteIterate P k) N)
    (fun k ↦ partialSum_discreteIterate_le P N k)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (partialSum_nonneg P N) h)

/-- If $P$ has infinite support, then every partial sum satisfies $S_N(P) < 1$. -/
theorem partialSum_lt_one_of_infinite_support (P : PMF ℕ+) (hinf : P.support.Infinite) (N : ℕ) :
    partialSum P N < 1 := by
  obtain ⟨m, hm_supp, hm_notS⟩ := Set.Infinite.exists_notMem_finset hinf (initFinset N)
  have hle : ∑ n ∈ insert m (initFinset N), (P n).toReal ≤ 1 := (hasSum_pmf_toReal P).tsum_eq ▸
    (hasSum_pmf_toReal P).summable.sum_le_tsum _ fun _ _ ↦ ENNReal.toReal_nonneg
  rw [Finset.sum_insert hm_notS, ← partialSum_eq_sum_initFinset] at hle
  linarith [ENNReal.toReal_pos hm_supp (P.apply_ne_top m)]

/-- If $P$ has infinite support, then $S_N(P^{(k)}) \to 0$ as $k \to \infty$ for every $N$. -/
theorem tendsto_partialSum_discreteIterate_zero_of_infinite_support (P : PMF ℕ+)
    (hinf : P.support.Infinite) (N : ℕ) :
    Tendsto (fun k : ℕ ↦ partialSum (discreteIterate P k) N) atTop (nhds 0) :=
  tendsto_partialSum_discreteIterate_zero P N (partialSum_lt_one_of_infinite_support P hinf N)

private theorem dirichletConv_max_support {P Q : PMF ℕ+} {n₁ n₂ : ℕ+}
    (hP : ∀ m : ℕ+, n₁ < m → P m = 0) (hQ : ∀ m : ℕ+, n₂ < m → Q m = 0) :
    dirichletConv P Q (n₁ * n₂) = P n₁ * Q n₂ ∧
      ∀ m : ℕ+, n₁ * n₂ < m → dirichletConv P Q m = 0 := by
  have hz : ∀ a b, (n₁ < a ∨ n₂ < b) → P a * Q b = 0 :=
    fun a b h ↦ h.elim (fun ha ↦ by simp [hP a ha]) (fun hb ↦ by simp [hQ b hb])
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [dirichletConv_apply_eq_tsum, tsum_eq_single (n₁, n₂)]; · simp
    rintro ⟨a, b⟩ hne; split_ifs with hmul
    · by_cases h : n₁ < a ∨ n₂ < b; · exact hz a b h
      push Not at h; obtain ⟨rfl, rfl⟩ := pnat_mul_eq_of_le h.1 h.2 hmul.symm; exact (hne rfl).elim
    · rfl
  · rw [dirichletConv_apply_eq_tsum]
    refine (tsum_congr fun ⟨a, b⟩ ↦ ?_).trans tsum_zero; split_ifs with hmul
    · by_cases h : n₁ < a ∨ n₂ < b; · exact hz a b h
      push Not at h; exact (not_le_of_gt hm (hmul ▸ mul_le_mul' h.1 h.2)).elim
    · rfl

/-- Repaired maximum-support theorem (Sec. 2.1, line 228): if $n$ is the largest supported index
of $P$, then $P^{(k)}$ has largest supported index $n^k$ with mass $P(n)^k > 0$. -/
theorem discreteIterate_max_support (P : PMF ℕ+) (n : ℕ+) (hn : P n ≠ 0)
    (hmax : ∀ m : ℕ+, n < m → P m = 0) (k : ℕ) :
    discreteIterate P k (n ^ k) = (P n) ^ k ∧ discreteIterate P k (n ^ k) ≠ 0 ∧
      ∀ m : ℕ+, n ^ k < m → discreteIterate P k m = 0 := by
  induction k with
  | zero => exact ⟨by simp, by simp, fun m hm ↦ by
      rw [pow_zero] at hm; simp [discreteIterate_zero, PMF.pure_apply, hm.ne']⟩
  | succ k ih =>
    obtain ⟨heq, _, hvan⟩ := ih; obtain ⟨hprod, hvan'⟩ := dirichletConv_max_support hmax hvan
    rw [pow_succ', discreteIterate_succ, hprod, heq, ← pow_succ']
    exact ⟨rfl, pow_ne_zero (k + 1) hn, hvan'⟩

/-- Counterexample to Sec. 2.1 (line 228) claiming $p^{(3)}_{n^4} > 0$: for
$P = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$ ($n = 2$), $P^{(3)}(2^3) \ne 0$ and
$P^{(3)}(2^4) = 0$. -/
theorem erratum_discreteIterate_third_fourth_power :
    ∃ P : PMF ℕ+, ¬ IsPointMass P ∧ P 2 ≠ 0 ∧ (∀ m : ℕ+, 2 < m → P m = 0) ∧
      discreteIterate P 3 (2 ^ 3) ≠ 0 ∧ discreteIterate P 3 (2 ^ 4) = 0 := by
  let f : ℕ+ → ℝ≥0∞ := fun m ↦ if m = 1 ∨ m = 2 then 2⁻¹ else 0
  have hf_sum : HasSum f 1 :=
    (show ∑ m ∈ ({1, 2} : Finset ℕ+), f m = 1 by
      rw [Finset.sum_pair (by decide : (1 : ℕ+) ≠ 2)]; simp [f, ENNReal.inv_two_add_inv_two]) ▸
    hasSum_sum_of_ne_finset_zero (s := ({1, 2} : Finset ℕ+)) fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm; simp [f, hm.1, hm.2]
  let P : PMF ℕ+ := ⟨f, hf_sum⟩
  have hP2 : P 2 ≠ 0 := by change f 2 ≠ 0; simp [f]
  have hmax : ∀ m : ℕ+, 2 < m → P m = 0 := fun m hm ↦ by
    change f m = 0; simp [f, ne_of_gt (lt_trans (by decide : (1 : ℕ+) < 2) hm), hm.ne']
  obtain ⟨_, h3_ne, h3_van⟩ := discreteIterate_max_support P 2 hP2 hmax 3
  exact ⟨P, fun ⟨k, hk⟩ ↦ (not_le_of_gt (ENNReal.inv_lt_one.mpr (by norm_num : (1 : ℝ≥0∞) < 2)))
    (hk ▸ (show f k ≤ 2⁻¹ by dsimp [f]; split_ifs <;> simp)), hP2, hmax, h3_ne,
    h3_van (2 ^ 4) (by decide)⟩

end DiscreteMarkovProcess

end Papers.arxiv_2609_21438
