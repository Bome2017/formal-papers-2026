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

public import Papers.arxiv_2609_21438.GenBosonTransform

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Symmetric-Product Norm, Lemma 4, and Autocorrelation Lower Bound

Formalization of the first half of Section 5.1 of J. Fransson and A. P. Sowa,
*Entanglement-Inducing Quantum Markov Processes* (`arXiv:2609.21438v1`): the symmetric-product
norm, divisor-sum identity, Lemma 4, multiplicative autocorrelation, and the norm lower bound.
-/

public section

namespace Papers.arxiv_2609_21438

open Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Real Topology

/-- Squared $\ell^2$-norm expansion of a `FockSpace` vector. -/
theorem fock_norm_sq_eq_tsum (ψ : FockSpace) : ‖ψ‖ ^ 2 = ∑' n : ℕ+, ‖ψ n‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) ψ

/-- Square-summability of coordinate norms in `FockSpace`. -/
theorem fock_summable_norm_sq (ψ : FockSpace) : Summable fun n : ℕ+ ↦ ‖ψ n‖ ^ 2 := by
  simpa using (lp.memℓp ψ).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)

private lemma memℓp_of_summable_norm_sq {x : ℕ+ → ℂ} (hx : Summable fun n : ℕ+ ↦ ‖x n‖ ^ 2) :
    Memℓp x 2 := by
  rw [memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]; simpa using hx

private lemma omegaTotal_eq_cardFactors (n : ℕ+) :
    omegaTotal n = ArithmeticFunction.cardFactors (n : ℕ) := by
  rw [omegaTotal_eq_sum_factorization, ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization]

/-- Construct a `ℕ+` from a natural number and positivity proof. -/
def toPNat (k : ℕ) (hk : 0 < k) : ℕ+ := ⟨k, hk⟩

@[simp] theorem toPNat_coe (k : ℕ) (hk : 0 < k) : (toPNat k hk : ℕ) = k := by rfl

/-- Finite interval $[1, n]$ inside $\mathbb{N}^+$. -/
def pnatIcc (n : ℕ) : Finset ℕ+ :=
  (Finset.Icc 1 n).attach.image fun k ↦ toPNat k.1 (Finset.mem_Icc.mp k.2).1

theorem mem_pnatIcc {n : ℕ} {m : ℕ+} : m ∈ pnatIcc n ↔ (m : ℕ) ≤ n := by
  unfold pnatIcc; rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨k, hk⟩, _, hkm⟩
    have hm : (m : ℕ) = k := (congrArg PNat.val hkm).symm
    exact hm ▸ (Finset.mem_Icc.mp hk).2
  · intro h
    refine ⟨⟨(m : ℕ), Finset.mem_Icc.mpr ⟨m.pos, h⟩⟩, Finset.mem_attach _ _, PNat.eq rfl⟩

theorem card_pnatIcc (n : ℕ) : (pnatIcc n).card = n := by
  have hinj : Function.Injective fun k : {x // x ∈ Finset.Icc 1 n} ↦
      toPNat k.1 (Finset.mem_Icc.mp k.2).1 :=
    fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)
  unfold pnatIcc
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Nat.card_Icc]; omega

/-- Multiplication fiber $\{(a, b) \in \mathbb{N}^+ \times \mathbb{N}^+ : ab = m\}$. -/
abbrev MulFiber (m : ℕ+) := (fun p : ℕ+ × ℕ+ ↦ p.1 * p.2) ⁻¹' {m}

/-- Equivalence between divisors of $m$ and the multiplication fiber `MulFiber m`. -/
def divEquivMulFiber (m : ℕ+) : {d // d ∈ (m : ℕ).divisors} ≃ MulFiber m where
  toFun d :=
    let h1 := Nat.pos_of_mem_divisors d.2
    let hd := Nat.dvd_of_mem_divisors d.2
    ⟨(toPNat d.1 h1, toPNat ((m : ℕ) / d.1) (Nat.div_pos (Nat.le_of_dvd m.pos hd) h1)),
      PNat.eq (Nat.mul_div_cancel' hd)⟩
  invFun p := ⟨(p.1.1 : ℕ), Nat.mem_divisors.mpr
    ⟨⟨(p.1.2 : ℕ), (congrArg PNat.val p.2).symm⟩, m.ne_zero⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := Subtype.ext <| Prod.ext (PNat.eq rfl) <| PNat.eq <| by
    change (m : ℕ) / (p.1.1 : ℕ) = (p.1.2 : ℕ)
    rw [← congrArg PNat.val p.2]; exact Nat.mul_div_cancel_left _ p.1.1.pos

theorem tsum_mulFiber_eq_sum_divisors {β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    (m : ℕ+) (f : ℕ+ → ℕ+ → β) :
    (∑' p : MulFiber m, f p.1.1 p.1.2) =
      ∑ d ∈ (m : ℕ).divisors, if h : 0 < d ∧ 0 < (m : ℕ) / d then
        f (toPNat d h.1) (toPNat ((m : ℕ) / d) h.2) else 0 := by
  rw [← (divEquivMulFiber m).tsum_eq, tsum_fintype, ← Finset.sum_coe_sort (m : ℕ).divisors]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have h1 := Nat.pos_of_mem_divisors d.2
  have h2 := Nat.div_pos (Nat.le_of_dvd m.pos (Nat.dvd_of_mem_divisors d.2)) h1
  simp only [h1, h2, and_self, ↓reduceDIte]; rfl

/-! ### Section 1: Symmetric Product Norm and Lemma 4 -/

/-- Squared $\ell^2$-norm of the symmetric product $x \odot x$. -/
noncomputable def symProdSqNorm (x : ℕ+ → ℂ) : ℝ := ∑' n : ℕ+, ‖dirichletProd x x n‖ ^ 2

theorem symProdSqNorm_eq_tsum (x : ℕ+ → ℂ) :
    symProdSqNorm x = ∑' n : ℕ+, ‖dirichletProd x x n‖ ^ 2 := by rfl

/-- Divisor-sum expansion of `dirichletProd x ψ r` for `ψ : FockSpace`. -/
theorem dirichletProd_fock_apply (x : ℕ+ → ℂ) (ψ : FockSpace) (r : ℕ+) :
    dirichletProd x ψ r = ∑ d ∈ (r : ℕ).divisors,
      if h : 0 < d ∧ 0 < (r : ℕ) / d then
        x (toPNat d h.1) * ψ (toPNat ((r : ℕ) / d) h.2) else 0 := by
  classical
  let toDiv : {m // m ∈ (r : ℕ).divisors} → ℕ+ := fun d ↦ toPNat d.1 (Nat.pos_of_mem_divisors d.2)
  have hinj : Function.Injective toDiv := fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)
  rw [dirichletProd_eq_tsum_genCreate_apply,
    tsum_eq_sum (s := (r : ℕ).divisors.attach.image toDiv)]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), ← Finset.sum_attach (r : ℕ).divisors]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hdvd := Nat.dvd_of_mem_divisors d.2; have h1 := Nat.pos_of_mem_divisors d.2
    have h2 := Nat.div_pos (Nat.le_of_dvd r.pos hdvd) h1
    have hdvd' : ((toDiv d : ℕ+) : ℕ) ∣ (r : ℕ) := hdvd
    rw [genCreate_apply]
    simp only [hdvd', h1, h2, and_self, ↓reduceDIte]; rfl
  · intro n hn
    have hnd : ¬ (n : ℕ) ∣ (r : ℕ) := fun hd ↦ hn <| Finset.mem_image.mpr
      ⟨⟨(n : ℕ), Nat.mem_divisors.mpr ⟨hd, r.ne_zero⟩⟩, Finset.mem_attach _ _, PNat.eq rfl⟩
    simp [genCreate_apply_of_not_dvd n ψ r hnd]

/-- Multiplication-fiber expansion of `dirichletProd x ψ m`. -/
theorem dirichletProd_eq_tsum_fiber (x : ℕ+ → ℂ) (ψ : FockSpace) (m : ℕ+) :
    dirichletProd x ψ m = ∑' p : MulFiber m, x p.1.1 * ψ p.1.2 := by
  rw [dirichletProd_fock_apply, tsum_mulFiber_eq_sum_divisors m fun a b ↦ x a * ψ b]

/-- Vanishing of `dirichletProd ψ φ m` outside total particle number $2N$. -/
theorem dirichletProd_eq_zero_of_ne_two_mul {N : ℕ} {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) {m : ℕ+}
    (hm : omegaTotal m ≠ 2 * N) : dirichletProd ψ φ m = 0 := by
  rw [dirichletProd_eq_tsum_fiber]
  refine (tsum_congr fun p ↦ ?_).trans tsum_zero
  have hom : omegaTotal p.1.1 + omegaTotal p.1.2 = omegaTotal m := by
    rw [← omegaTotal_mul, show p.1.1 * p.1.2 = m from p.2]
  by_cases ha : omegaTotal p.1.1 = N
  · rw [(mem_particleSubspace_iff N φ).mp hφ p.1.2 (by omega), mul_zero]
  · rw [(mem_particleSubspace_iff N ψ).mp hψ p.1.1 ha, zero_mul]

private lemma card_filter_fin_get_eq_count (L : List ℕ) (p : ℕ) :
    (Finset.univ.filter fun i : Fin L.length ↦ L.get i = p).card = L.count p := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [Finset.card_filter]
    change (∑ i : Fin (t.length + 1), if (a :: t).get i = p then 1 else 0) = List.count p (a :: t)
    rw [Fin.sum_univ_succ, List.count_cons, ← Finset.card_filter,
      show (Finset.univ.filter fun i : Fin t.length ↦ (a :: t).get i.succ = p) =
        Finset.univ.filter fun i : Fin t.length ↦ t.get i = p from rfl, ih]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, beq_iff_eq]
    by_cases h : a = p
    · simp [h]; omega
    · simp [h]

/-- Combinatorial divisor bound for Lemma 4: an integer $m$ with $\Omega(m) = 2N$ has at most
$\binom{2N}{N}$ divisors $d$ with $\Omega(d) = N$. -/
theorem card_divisors_omegaTotal_le_choose {m : ℕ+} {N : ℕ} (hm : omegaTotal m = 2 * N) :
    ((m : ℕ).divisors.filter fun d ↦ ArithmeticFunction.cardFactors d = N).card ≤
      Nat.choose (2 * N) N := by
  classical
  let L := (m : ℕ).primeFactorsList
  have hlen : L.length = 2 * N := by
    rw [omegaTotal_eq_cardFactors, ArithmeticFunction.cardFactors_apply] at hm; exact hm
  let g : Finset (Fin L.length) → ℕ := fun S ↦ ∏ i ∈ S, L.get i
  have hsub : ((m : ℕ).divisors.filter fun d ↦ ArithmeticFunction.cardFactors d = N) ⊆
      (Finset.powersetCard N (Finset.univ : Finset (Fin L.length))).image g := fun d hd ↦ by
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hd ⊢
    obtain ⟨⟨hdvd, _⟩, hdN⟩ := hd; have hd0 := ne_zero_of_dvd_ne_zero m.ne_zero hdvd
    choose F hFsub hFcard using fun p : ℕ ↦ Finset.exists_subset_card_eq (by
      rw [card_filter_fin_get_eq_count, Nat.primeFactorsList_count_eq]
      exact (Nat.factorization_le_iff_dvd hd0 m.ne_zero).mpr hdvd p :
      d.factorization p ≤ (Finset.univ.filter fun i : Fin L.length ↦ L.get i = p).card)
    have hdisj : ((m : ℕ).primeFactors : Set ℕ).PairwiseDisjoint F := fun p _ q _ hpq ↦
      Finset.disjoint_left.mpr fun i hp hq ↦ hpq <|
        ((Finset.mem_filter.mp (hFsub p hp)).2).symm.trans (Finset.mem_filter.mp (hFsub q hq)).2
    have hsupp := Nat.primeFactors_mono hdvd m.ne_zero
    refine ⟨(m : ℕ).primeFactors.biUnion F, ?_, ?_⟩
    · rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun p _ ↦ hFcard p,
        ← Finset.sum_subset hsupp fun p _ hpd ↦
          Finsupp.notMem_support_iff.mp (Nat.support_factorization d ▸ hpd)]
      simpa [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
        Nat.support_factorization] using hdN
    · dsimp only [g]; rw [Finset.prod_biUnion hdisj]
      trans ∏ p ∈ d.primeFactors, p ^ d.factorization p
      · have hzero : ∀ p ∈ (m : ℕ).primeFactors, p ∉ d.primeFactors → ∏ i ∈ F p, L.get i = 1 :=
          fun p _ hpd ↦ by
            have hc0 : (F p).card = 0 := by
              rw [hFcard p]; exact Finsupp.notMem_support_iff.mp (Nat.support_factorization d ▸ hpd)
            rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty]
        rw [← Finset.prod_subset hsupp hzero]
        exact Finset.prod_congr rfl fun p _ ↦ by
          rw [Finset.prod_congr rfl fun i hi ↦ (Finset.mem_filter.mp (hFsub p hi)).2,
            Finset.prod_const, hFcard p]
      · rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hd0]
  exact (Finset.card_le_card hsub).trans <|
    Finset.card_image_le.trans (by simp [Finset.card_powersetCard, hlen])

/-- Equality in the combinatorial divisor bound holds when $m$ is squarefree. -/
theorem card_divisors_omegaTotal_eq_choose_of_squarefree {m : ℕ+} {N : ℕ}
    (hm : omegaTotal m = 2 * N) (hsq : Squarefree (m : ℕ)) :
    ((m : ℕ).divisors.filter fun d ↦ ArithmeticFunction.cardFactors d = N).card =
      Nat.choose (2 * N) N := by
  classical
  have hcardP : (m : ℕ).primeFactors.card = 2 * N := by
    rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree m.ne_zero).mpr hsq,
      ← omegaTotal_eq_cardFactors, hm]
  let g : Finset ℕ → ℕ := fun S ↦ ∏ p ∈ S, p
  have hmem : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ q, q ∈ S ↔ q.Prime ∧ q ∣ g S := fun S hSp q ↦
    ⟨fun hq ↦ ⟨hSp q hq, Finset.dvd_prod_of_mem _ hq⟩, fun ⟨hq, hdvd⟩ ↦ by
      have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → q ∣ g S → q ∈ S := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _ h1; exact absurd (Nat.dvd_one.mp h1) hq.ne_one
        | insert a s ha ih =>
          intro hS' hqas
          change q ∣ ∏ p ∈ insert a s, p at hqas; rw [Finset.prod_insert ha] at hqas
          rcases hq.dvd_mul.mp hqas with hqa | hqs
          · rw [(Nat.prime_dvd_prime_iff_eq hq (hS' a (Finset.mem_insert_self a s))).mp hqa]
            exact Finset.mem_insert_self a s
          · exact Finset.mem_insert_of_mem
              (ih (fun p hp ↦ hS' p (Finset.mem_insert_of_mem hp)) hqs)
      exact haux S hSp hdvd⟩
  have hbij : ((m : ℕ).divisors.filter fun d ↦ ArithmeticFunction.cardFactors d = N) =
      (Finset.powersetCard N (m : ℕ).primeFactors).image g := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hdN⟩
      have hd0 := ne_zero_of_dvd_ne_zero m.ne_zero hdvd; have hsqd := hsq.squarefree_of_dvd hdvd
      refine ⟨d.primeFactors, ⟨Nat.primeFactors_mono hdvd m.ne_zero, ?_⟩,
        Nat.prod_primeFactors_of_squarefree hsqd⟩
      rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
        (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hd0).mpr hsqd]
      exact hdN
    · rintro ⟨S, ⟨hSsub, hScard⟩, rfl⟩
      have hSp : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hSsub hp)
      have hg0 : g S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hSp p hp).ne_zero
      have hdvd : g S ∣ (m : ℕ) :=
        (Finset.prod_dvd_prod_of_subset _ _ _ hSsub).trans
          (Nat.prod_primeFactors_of_squarefree hsq).dvd
      refine ⟨⟨hdvd, m.ne_zero⟩, ?_⟩
      rw [← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hg0).mpr
          (hsq.squarefree_of_dvd hdvd), ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
        show (g S).primeFactors = S from by
          ext q; rw [Nat.mem_primeFactors, hmem S hSp q]; simp [hg0],
        hScard]
  have hinj : Set.InjOn g (Finset.powersetCard N (m : ℕ).primeFactors) :=
    fun S₁ h₁ S₂ h₂ hEq ↦ by
      ext q
      rw [hmem S₁ (fun _ hp ↦ Nat.prime_of_mem_primeFactors ((Finset.mem_powersetCard.mp h₁).1 hp)),
        hmem S₂ (fun _ hp ↦ Nat.prime_of_mem_primeFactors ((Finset.mem_powersetCard.mp h₂).1 hp)),
        hEq]
  rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hcardP]

private lemma summable_and_tsum_dirichletProd_sq (ψ φ : FockSpace) :
    Summable (fun m : ℕ+ ↦ ∑ d ∈ (m : ℕ).divisors,
      if h : 0 < d ∧ 0 < (m : ℕ) / d then
        ‖ψ (toPNat d h.1)‖ ^ 2 * ‖φ (toPNat ((m : ℕ) / d) h.2)‖ ^ 2 else 0) ∧
    (∑' m : ℕ+, ∑ d ∈ (m : ℕ).divisors,
      if h : 0 < d ∧ 0 < (m : ℕ) / d then
        ‖ψ (toPNat d h.1)‖ ^ 2 * ‖φ (toPNat ((m : ℕ) / d) h.2)‖ ^ 2 else 0) =
      ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 := by
  have hprod : Summable fun p : ℕ+ × ℕ+ ↦ ‖ψ p.1‖ ^ 2 * ‖φ p.2‖ ^ 2 :=
    Summable.mul_of_nonneg (fock_summable_norm_sq ψ) (fock_summable_norm_sq φ)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
  have hfib := (hprod.hasSum.tsum_fiberwise (fun p : ℕ+ × ℕ+ ↦ p.1 * p.2)).congr_fun
    fun m ↦ (tsum_mulFiber_eq_sum_divisors m (fun a b ↦ ‖ψ a‖ ^ 2 * ‖φ b‖ ^ 2)).symm
  refine ⟨hfib.summable, hfib.tsum_eq.trans ?_⟩
  rw [← (fock_summable_norm_sq ψ).tsum_mul_tsum (fock_summable_norm_sq φ) hprod,
    fock_norm_sq_eq_tsum ψ, fock_norm_sq_eq_tsum φ]

/-- Dual sum identity:
$\sum_m \sum_{d \mid m} |\psi_d|^2 |\phi_{m/d}|^2 = \|\psi\|^2 \|\phi\|^2$. -/
theorem tsum_dirichletProd_norm_sq_eq_mul (ψ φ : FockSpace) :
    (∑' m : ℕ+, ∑ d ∈ (m : ℕ).divisors,
      if h : 0 < d ∧ 0 < (m : ℕ) / d then
        ‖ψ (toPNat d h.1)‖ ^ 2 * ‖φ (toPNat ((m : ℕ) / d) h.2)‖ ^ 2 else 0) =
      ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 :=
  (summable_and_tsum_dirichletProd_sq ψ φ).2

private lemma norm_dirichletProd_sq_le_choose {N : ℕ} {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) (m : ℕ+) :
    ‖dirichletProd ψ φ m‖ ^ 2 ≤
      (Nat.choose (2 * N) N : ℝ) * ∑ d ∈ (m : ℕ).divisors,
        if h : 0 < d ∧ 0 < (m : ℕ) / d then
          ‖ψ (toPNat d h.1)‖ ^ 2 * ‖φ (toPNat ((m : ℕ) / d) h.2)‖ ^ 2 else 0 := by
  classical
  by_cases hm : omegaTotal m = 2 * N
  · let D := (m : ℕ).divisors.filter fun d ↦ ArithmeticFunction.cardFactors d = N
    let term : ℕ → ℂ := fun d ↦ if h : 0 < d ∧ 0 < (m : ℕ) / d then
      ψ (toPNat d h.1) * φ (toPNat ((m : ℕ) / d) h.2) else 0
    have hrew : dirichletProd ψ φ m = ∑ d ∈ D, term d := by
      rw [dirichletProd_fock_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_; dsimp only [term]
      by_cases hN : ArithmeticFunction.cardFactors d = N
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hN h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hN]; split_ifs with hpos
        · have hne : omegaTotal (toPNat d hpos.1) ≠ N := by
            rw [omegaTotal_eq_cardFactors]; exact hN
          rw [(mem_particleSubspace_iff N ψ).mp hψ (toPNat d hpos.1) hne, zero_mul]
        · rfl
    have hcs : (∑ d ∈ D, ‖term d‖) ^ 2 ≤ (D.card : ℝ) * ∑ d ∈ D, ‖term d‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ ↦ (1 : ℝ)) (fun d ↦ ‖term d‖)
      simpa using h
    have h1 : ‖dirichletProd ψ φ m‖ ^ 2 ≤ (D.card : ℝ) * ∑ d ∈ D, ‖term d‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hrew ▸ norm_sum_le D term) 2).trans hcs
    refine h1.trans (mul_le_mul (Nat.cast_le.mpr (card_divisors_omegaTotal_le_choose hm)) ?_
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
    refine (Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [term]; split_ifs <;> simp [mul_pow]).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ by split_ifs <;> positivity)
  · rw [dirichletProd_eq_zero_of_ne_two_mul hψ hφ hm, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

/-- Bundled symmetric product $\psi \odot \phi \in \mathbb{H}^\odot$ for fixed-particle states
$\psi, \phi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$. -/
noncomputable def symMulFock {N : ℕ} {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) : FockSpace :=
  ⟨dirichletProd ψ φ, memℓp_of_summable_norm_sq <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (norm_dirichletProd_sq_le_choose hψ hφ) ((summable_and_tsum_dirichletProd_sq ψ φ).1.mul_left _)⟩

@[simp] theorem symMulFock_apply {N : ℕ} {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) (m : ℕ+) :
    symMulFock hψ hφ m = dirichletProd ψ φ m := by rfl

theorem symMulFock_mem_particleSubspace {N : ℕ} {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) :
    symMulFock hψ hφ ∈ particleSubspace (2 * N) :=
  (mem_particleSubspace_iff (2 * N) _).mpr fun _ hm ↦ dirichletProd_eq_zero_of_ne_two_mul hψ hφ hm

theorem symMulFock_comm {N : ℕ} {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) :
    symMulFock hψ hφ = symMulFock hφ hψ := by ext m; exact congrFun (dirichletProd_comm ψ φ) m

theorem symMulFock_add_left {N : ℕ} {ψ₁ ψ₂ φ : FockSpace}
    (hψ₁ : ψ₁ ∈ particleSubspace N) (hψ₂ : ψ₂ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) :
    symMulFock ((particleSubspace N).add_mem hψ₁ hψ₂) hφ =
      symMulFock hψ₁ hφ + symMulFock hψ₂ hφ := by
  ext m; simp only [symMulFock_apply, lp.coeFn_add, Pi.add_apply, dirichletProd_eq_tsum_fiber]
  have : Finite (MulFiber m) := Finite.of_equiv _ (divEquivMulFiber m)
  rw [← Summable.tsum_add Summable.of_finite Summable.of_finite]
  exact tsum_congr fun _ ↦ add_mul _ _ _

theorem symMulFock_sub_left {N : ℕ} {ψ₁ ψ₂ φ : FockSpace}
    (hψ₁ : ψ₁ ∈ particleSubspace N) (hψ₂ : ψ₂ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) :
    symMulFock ((particleSubspace N).sub_mem hψ₁ hψ₂) hφ =
      symMulFock hψ₁ hφ - symMulFock hψ₂ hφ := by
  ext m; simp only [symMulFock_apply, lp.coeFn_sub, Pi.sub_apply, dirichletProd_eq_tsum_fiber]
  have : Finite (MulFiber m) := Finite.of_equiv _ (divEquivMulFiber m)
  rw [← Summable.tsum_sub Summable.of_finite Summable.of_finite]
  exact tsum_congr fun _ ↦ sub_mul _ _ _

theorem symMulFock_sub_right {N : ℕ} {ψ φ₁ φ₂ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ₁ : φ₁ ∈ particleSubspace N) (hφ₂ : φ₂ ∈ particleSubspace N) :
    symMulFock hψ ((particleSubspace N).sub_mem hφ₁ hφ₂) =
      symMulFock hψ hφ₁ - symMulFock hψ hφ₂ := by
  rw [symMulFock_comm, symMulFock_sub_left hφ₁ hφ₂ hψ, symMulFock_comm hφ₁ hψ,
    symMulFock_comm hφ₂ hψ]

/-- **Lemma 4**: for $\psi, \phi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$,
$\|\psi \odot \phi\|^2 \le \binom{2N}{N} \|\psi\|^2 \|\phi\|^2$. -/
theorem norm_symMulFock_sq_le {N : ℕ} {ψ φ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) (hφ : φ ∈ particleSubspace N) :
    ‖symMulFock hψ hφ‖ ^ 2 ≤ (Nat.choose (2 * N) N : ℝ) * ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 := by
  rw [fock_norm_sq_eq_tsum]
  have hsumL : Summable fun n : ℕ+ ↦ ‖dirichletProd ψ φ n‖ ^ 2 :=
    (fock_summable_norm_sq (symMulFock hψ hφ)).congr fun n ↦ by rw [symMulFock_apply]
  have hsumR : Summable fun m : ℕ+ ↦ (Nat.choose (2 * N) N : ℝ) * ∑ d ∈ (m : ℕ).divisors,
      if h : 0 < d ∧ 0 < (m : ℕ) / d then
        ‖ψ (toPNat d h.1)‖ ^ 2 * ‖φ (toPNat ((m : ℕ) / d) h.2)‖ ^ 2 else 0 :=
    (summable_and_tsum_dirichletProd_sq ψ φ).1.mul_left _
  simp_rw [symMulFock_apply]
  refine (Summable.tsum_le_tsum (norm_dirichletProd_sq_le_choose hψ hφ) hsumL hsumR).trans_eq ?_
  rw [tsum_mul_left, tsum_dirichletProd_norm_sq_eq_mul, mul_assoc]

/-! ### Section 2: Multiplicative Autocorrelation and Lower Bound -/

/-- Pair $(a, c) \in \mathbb{N}^+ \times \mathbb{N}^+$ with ratio $a/c = q \in \mathbb{Q}$. -/
abbrev RatioPair (q : ℚ) := {p : ℕ+ × ℕ+ // (p.1 : ℚ) / (p.2 : ℚ) = q}

/-- Multiplicative autocorrelation at ratio $q \in \mathbb{Q}$:
$A_{x,y}(q) = \sum_{a/c = q} \overline{x_a} y_c$. -/
noncomputable def autoCorr (x y : ℕ+ → ℂ) (q : ℚ) : ℂ :=
  ∑' p : RatioPair q, star (x p.1.1) * y p.1.2

theorem autoCorr_eq_tsum (x y : ℕ+ → ℂ) (q : ℚ) :
    autoCorr x y q = ∑' p : RatioPair q, star (x p.1.1) * y p.1.2 := by rfl

private lemma ratioPair_fst_inj (q : ℚ) : Function.Injective (fun p : RatioPair q ↦ p.1.1) := by
  intro ⟨⟨a₁, c₁⟩, h₁⟩ ⟨⟨a₂, c₂⟩, h₂⟩ h; dsimp at h; subst h
  have hq : ((a₁ : ℕ) : ℚ) / ((c₁ : ℕ) : ℚ) = ((a₁ : ℕ) : ℚ) / ((c₂ : ℕ) : ℚ) := h₁.trans h₂.symm
  have ha0 : ((a₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a₁.ne_zero
  have hc1 : ((c₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c₁.ne_zero
  have hc2 : ((c₂ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c₂.ne_zero
  have hmul : ((c₁ : ℕ) : ℚ) = ((c₂ : ℕ) : ℚ) := by
    field_simp [hc1, hc2] at hq
    exact hq.symm
  exact Subtype.ext (Prod.ext rfl (PNat.eq (Nat.cast_injective hmul)))

private lemma ratioPair_snd_inj (q : ℚ) : Function.Injective (fun p : RatioPair q ↦ p.1.2) := by
  intro ⟨⟨a₁, c₁⟩, h₁⟩ ⟨⟨a₂, c₂⟩, h₂⟩ h; dsimp at h; subst h
  exact Subtype.ext (Prod.ext (PNat.eq (Nat.cast_injective
    ((div_left_inj₀ (Nat.cast_ne_zero.mpr c₁.ne_zero)).mp (h₁.trans h₂.symm)))) rfl)

theorem summable_autoCorr_norm (ψ φ : FockSpace) (q : ℚ) :
    Summable fun p : RatioPair q ↦ ‖ψ p.1.1‖ * ‖φ p.1.2‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun p ↦ by
      change ‖ψ p.1.1‖ * ‖φ p.1.2‖ ≤ (1 / 2 : ℝ) * (‖ψ p.1.1‖ ^ 2 + ‖φ p.1.2‖ ^ 2)
      nlinarith [sq_nonneg (‖ψ p.1.1‖ - ‖φ p.1.2‖)])
    ((((fock_summable_norm_sq ψ).comp_injective (ratioPair_fst_inj q)).add
      ((fock_summable_norm_sq φ).comp_injective (ratioPair_snd_inj q))).mul_left (1 / 2 : ℝ))

theorem autoCorr_self_one (ψ : FockSpace) : autoCorr ψ ψ 1 = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  let e : ℕ+ ≃ RatioPair 1 :=
    { toFun := fun n ↦ ⟨(n, n), div_self (Nat.cast_ne_zero.mpr n.ne_zero)⟩
      invFun := fun p ↦ p.1.1, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨a, c⟩, h⟩ ↦ by
        have h' : ((a : ℕ) : ℚ) / ((c : ℕ) : ℚ) = 1 := h
        have hca : c = a := PNat.eq <| Nat.cast_injective (R := ℚ) <|
          ((div_eq_one_iff_eq (Nat.cast_ne_zero.mpr c.ne_zero)).mp h').symm
        subst hca; rfl }
  rw [autoCorr, ← e.tsum_eq, fock_norm_sq_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  change star (ψ n) * ψ n = ((‖ψ n‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

theorem autoCorr_identity_l1 (x y : FockSpace)
    (hx : Summable fun n : ℕ+ ↦ ‖x n‖) (hy : Summable fun n : ℕ+ ↦ ‖y n‖) :
    Summable (fun n : ℕ+ ↦ ‖dirichletProd x y n‖ ^ 2) ∧
    Summable (fun q : ℚ ↦ ‖autoCorr x y q‖ ^ 2) ∧
    (∑' n : ℕ+, ‖dirichletProd x y n‖ ^ 2) = ∑' q : ℚ, ‖autoCorr x y q‖ ^ 2 := by
  let T := {t : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) // t.1.1 * t.1.2 = t.2.1 * t.2.2}
  let F : T → ℂ := fun t ↦ star (x t.1.1.1) * star (y t.1.1.2) * (x t.1.2.1 * y t.1.2.2)
  have hxy : Summable fun p : ℕ+ × ℕ+ ↦ ‖x p.1‖ * ‖y p.2‖ :=
    Summable.mul_of_nonneg hx hy (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hF : Summable F := Summable.of_norm <|
    ((Summable.mul_of_nonneg hxy hxy
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).subtype _).congr
      fun _ ↦ by simp [F]
  let f₁ : T → ℕ+ := fun t ↦ t.1.1.1 * t.1.1.2
  have hfib₁ : ∀ m : ℕ+, ((‖dirichletProd x y m‖ ^ 2 : ℝ) : ℂ) =
      ∑' t : f₁ ⁻¹' {m}, F t := fun m ↦ by
      let e : MulFiber m × MulFiber m ≃ f₁ ⁻¹' {m} :=
        { toFun := fun ⟨p₁, p₂⟩ ↦ ⟨⟨(p₁.1, p₂.1), p₁.2.trans p₂.2.symm⟩, p₁.2⟩
          invFun := fun t ↦ (⟨t.1.1.1, t.2⟩, ⟨t.1.1.2, t.1.2.symm.trans t.2⟩)
          left_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
      have : Finite (MulFiber m) := Finite.of_equiv _ (divEquivMulFiber m)
      have hf : (fun p : MulFiber m × MulFiber m ↦ F (e p)) =
          fun p ↦ (star (x p.1.1.1) * star (y p.1.1.2)) * (x p.2.1.1 * y p.2.1.2) := rfl
      have hm := tsum_mul_tsum_of_summable_norm
        (f := fun p : MulFiber m ↦ star (x p.1.1) * star (y p.1.2))
        (g := fun p : MulFiber m ↦ x p.1.1 * y p.1.2) Summable.of_finite Summable.of_finite
      have h1 : (∑' p : MulFiber m, star (x p.1.1) * star (y p.1.2)) =
          star (dirichletProd x y m) := by
        rw [dirichletProd_eq_tsum_fiber, Complex.star_def, Complex.conj_tsum]
        exact tsum_congr fun p ↦ by rw [← Complex.star_def, star_mul, mul_comm]
      have h2 : (∑' p : MulFiber m, x p.1.1 * y p.1.2) = dirichletProd x y m :=
        (dirichletProd_eq_tsum_fiber x y m).symm
      rw [← e.tsum_eq, hf, ← hm, h1, h2, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  let f₂ : T → ℚ := fun t ↦ (t.1.1.1 : ℚ) / (t.1.2.2 : ℚ)
  have hfib₂ : ∀ q : ℚ, ((‖autoCorr x y q‖ ^ 2 : ℝ) : ℂ) = ∑' t : f₂ ⁻¹' {q}, F t := fun q ↦ by
    let e : RatioPair q × RatioPair q ≃ f₂ ⁻¹' {q} :=
      { toFun := fun ⟨⟨⟨a, c⟩, h1⟩, ⟨⟨b, d⟩, h2⟩⟩ ↦
          ⟨⟨((a, d), (b, c)), PNat.eq <| Nat.cast_injective (R := ℚ) <| by
            have := h1.trans h2.symm
            field_simp [Nat.cast_ne_zero.mpr c.ne_zero, Nat.cast_ne_zero.mpr d.ne_zero] at this
            push_cast; linarith⟩, h1⟩
        invFun := fun ⟨⟨⟨⟨a, d⟩, ⟨b, c⟩⟩, hc⟩, hq⟩ ↦
          (⟨(a, c), hq⟩, ⟨(b, d), by
            have hc' : (a : ℚ) * (d : ℚ) = (b : ℚ) * (c : ℚ) := by
              exact_mod_cast congrArg PNat.val hc
            have hq' : (a : ℚ) / (c : ℚ) = q := hq
            rw [← hq']
            field_simp [Nat.cast_ne_zero.mpr c.ne_zero, Nat.cast_ne_zero.mpr d.ne_zero]
            linarith⟩)
        left_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    have hL : Summable fun p : RatioPair q ↦ ‖star (x p.1.1) * y p.1.2‖ :=
      (summable_autoCorr_norm x y q).congr fun _ ↦ by simp
    have hR : Summable fun p : RatioPair q ↦ ‖x p.1.1 * star (y p.1.2)‖ :=
      (summable_autoCorr_norm x y q).congr fun _ ↦ by simp
    have hf : (fun p : RatioPair q × RatioPair q ↦ F (e p)) =
        fun p ↦ (star (x p.1.1.1) * y p.1.1.2) * (x p.2.1.1 * star (y p.2.1.2)) := by
      ext ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩; dsimp [e, F]; ring
    have hprod2 := tsum_mul_tsum_of_summable_norm hL hR
    have hconj : (∑' p : RatioPair q, x p.1.1 * star (y p.1.2)) = star (autoCorr x y q) := by
      rw [autoCorr, Complex.star_def, Complex.conj_tsum]
      exact tsum_congr fun _ ↦ by simp
    rw [← e.tsum_eq, hf, ← hprod2, ← autoCorr, hconj, mul_comm, Complex.star_def,
      Complex.conj_mul', Complex.ofReal_pow]
  have hs₁ := (hF.hasSum.tsum_fiberwise f₁).congr_fun hfib₁
  have hs₂ := (hF.hasSum.tsum_fiberwise f₂).congr_fun hfib₂
  refine ⟨Complex.summable_ofReal.mp hs₁.summable, Complex.summable_ofReal.mp hs₂.summable,
    Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_tsum, Complex.ofReal_tsum, hs₁.tsum_eq, hs₂.tsum_eq]

private noncomputable def smoothWeight (M : ℕ) (r : ℝ) (n : ℕ+) : ℝ :=
  if ∀ p ∈ (n : ℕ).primeFactors, p ≤ M then r ^ omegaTotal n else 0

private lemma smoothWeight_mul (M : ℕ) (r : ℝ) (a b : ℕ+) :
    smoothWeight M r (a * b) = smoothWeight M r a * smoothWeight M r b := by
  have hpf : (∀ p ∈ ((a * b : ℕ+) : ℕ).primeFactors, p ≤ M) ↔
      (∀ p ∈ (a : ℕ).primeFactors, p ≤ M) ∧ (∀ p ∈ (b : ℕ).primeFactors, p ≤ M) := by
    rw [PNat.mul_coe, Nat.primeFactors_mul a.ne_zero b.ne_zero]
    simp [Finset.mem_union, or_imp, forall_and]
  simp only [smoothWeight, omegaTotal_mul, pow_add]; split_ifs with h1 h2 h3 <;> simp_all

private lemma summable_smoothWeight (M : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (smoothWeight M r) := by
  have hpow : ∀ k : ℕ, Summable fun e : Fin k → ℕ ↦ ∏ i : Fin k, r ^ e i := fun k ↦ by
    induction k with
    | zero => exact Summable.of_finite
    | succ k ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ ℕ)).summable_iff]
      refine (Summable.mul_of_nonneg (summable_geometric_of_lt_one hr0 hr1) ih
        (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr0 _)).congr
        fun ⟨a, g⟩ ↦ ?_
      change r ^ a * ∏ i, r ^ g i = ∏ i, r ^ Fin.cons a g i; rw [Fin.prod_univ_succ]; simp
  let P (n : ℕ+) : Prop := ∀ p ∈ (n : ℕ).primeFactors, p ≤ M
  let emb : {n : ℕ+ // P n} → (Fin (M + 1) → ℕ) := fun n i ↦ (n.1 : ℕ).factorization i
  have hinj : Function.Injective emb := fun a b h ↦ Subtype.ext <| PNat.eq <|
    Nat.factorization_inj a.1.ne_zero b.1.ne_zero <| Finsupp.ext fun p ↦ by
      by_cases hp : p ≤ M
      · exact congrFun h ⟨p, Nat.lt_succ_of_le hp⟩
      · have h0 : ∀ n : {n : ℕ+ // P n}, (n.1 : ℕ).factorization p = 0 := fun n ↦
          Finsupp.notMem_support_iff.mp fun hm ↦
            hp (n.2 p (Nat.support_factorization (n.1 : ℕ) ▸ hm))
        rw [h0 a, h0 b]
  have hsub : Summable fun n : {n : ℕ+ // P n} ↦ smoothWeight M r n.1 :=
    ((hpow (M + 1)).comp_injective hinj).congr fun n ↦ by
      dsimp only [Function.comp_apply, emb, smoothWeight]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd n.2 h, Finset.prod_pow_eq_pow_sum,
        Fin.sum_univ_eq_sum_range, omegaTotal_eq_sum_factorization]
      congr 1; symm; refine Finset.sum_subset
        (fun p hp ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (n.2 p hp)))
        (fun p _ hnp ↦ Finsupp.notMem_support_iff.mp (Nat.support_factorization (n.1 : ℕ) ▸ hnp))
  exact (Subtype.val_injective.summable_iff fun n hn ↦ by
    have hnp : ¬ P n := fun hp ↦ hn ⟨⟨n, hp⟩, rfl⟩
    exact ite_eq_right_iff.mpr fun hp ↦ absurd hp hnp).mp hsub

private lemma norm_pow_four_add_autoCorr_sq_le (ψ : FockSpace)
    (hsum : Summable fun n : ℕ+ ↦ ‖dirichletProd ψ ψ n‖ ^ 2) {q : ℚ} (hq : q ≠ 1) :
    ‖ψ‖ ^ 4 + ‖autoCorr ψ ψ q‖ ^ 2 ≤ ∑' n : ℕ+, ‖dirichletProd ψ ψ n‖ ^ 2 := by
  let r : ℕ → ℝ := fun k ↦ (1 : ℝ) - (1 : ℝ) / ((k : ℝ) + (2 : ℝ))
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ by
    dsimp [r]; rw [sub_nonneg, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr1 : ∀ k, r k < 1 := fun k ↦ by
    dsimp [r]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hsw : ∀ k n, 0 ≤ smoothWeight k (r k) n ∧ smoothWeight k (r k) n ≤ 1 := fun k n ↦ by
    dsimp only [smoothWeight]; split_ifs
    · exact ⟨pow_nonneg (hr0 k) _, pow_le_one₀ (hr0 k) (hr1 k).le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  let x : ℕ → FockSpace := fun k ↦ ⟨fun n ↦ (smoothWeight k (r k) n : ℂ) * ψ n,
    memℓp_of_summable_norm_sq <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsw k n).1, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [(hsw k n).1, (hsw k n).2]))
      (fock_summable_norm_sq ψ)⟩
  have hx_l1 : ∀ k, Summable fun n : ℕ+ ↦ ‖x k n‖ := fun k ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      change ‖(smoothWeight k (r k) n : ℂ) * ψ n‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsw k n).1]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) ψ n) (hsw k n).1)
      ((summable_smoothWeight k (hr0 k) (hr1 k)).mul_right ‖ψ‖)
  have hstep : ∀ k, ‖autoCorr (x k) (x k) 1‖ ^ 2 + ‖autoCorr (x k) (x k) q‖ ^ 2 ≤
      ∑' n : ℕ+, ‖dirichletProd ψ ψ n‖ ^ 2 := fun k ↦ by
    obtain ⟨hsm, hsq, hEq⟩ := autoCorr_identity_l1 (x k) (x k) (hx_l1 k) (hx_l1 k)
    have hdp : ∀ m : ℕ+, dirichletProd (x k) (x k) m =
        (smoothWeight k (r k) m : ℂ) * dirichletProd ψ ψ m := fun m ↦ by
      rw [dirichletProd_eq_tsum_fiber, dirichletProd_eq_tsum_fiber, ← tsum_mul_left]
      refine tsum_congr fun p ↦ ?_
      change ((smoothWeight k (r k) p.1.1 : ℂ) * ψ _) * ((smoothWeight k (r k) p.1.2 : ℂ) * ψ _) = _
      have hmul : smoothWeight k (r k) p.1.1 * smoothWeight k (r k) p.1.2 =
          smoothWeight k (r k) m := by rw [← smoothWeight_mul, show p.1.1 * p.1.2 = m from p.2]
      rw [← hmul, Complex.ofReal_mul]; ring
    calc ‖autoCorr (x k) (x k) 1‖ ^ 2 + ‖autoCorr (x k) (x k) q‖ ^ 2
        = ∑ s ∈ ({1, q} : Finset ℚ), ‖autoCorr (x k) (x k) s‖ ^ 2 :=
          (Finset.sum_pair (f := fun s : ℚ ↦ ‖autoCorr (x k) (x k) s‖ ^ 2) hq.symm).symm
      _ ≤ ∑' m : ℕ+, ‖dirichletProd (x k) (x k) m‖ ^ 2 :=
          hEq ▸ hsq.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      _ ≤ ∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2 := Summable.tsum_le_tsum (fun m ↦ by
          rw [hdp m, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsw k m).1, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (by nlinarith [(hsw k m).1, (hsw k m).2])) hsm hsum
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    simpa [r] using h
  have hsw_lim : ∀ n : ℕ+, Tendsto (fun k ↦ smoothWeight k (r k) n) atTop (𝓝 1) := fun n ↦ by
    have hev : ∀ᶠ k in atTop, smoothWeight k (r k) n = r k ^ omegaTotal n :=
      eventually_atTop.mpr ⟨(n : ℕ), fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd (fun p hp ↦
        (Nat.le_of_dvd n.pos (Nat.dvd_of_mem_primeFactors hp)).trans hk) h⟩
    exact (show Tendsto (fun k ↦ r k ^ omegaTotal n) atTop (𝓝 1) by
      simpa using hr_lim.pow (omegaTotal n)).congr' (hev.mono fun _ h ↦ h.symm)
  have hlim : ∀ s : ℚ, Tendsto (fun k ↦ autoCorr (x k) (x k) s) atTop (𝓝 (autoCorr ψ ψ s)) :=
    fun s ↦ tendsto_tsum_of_dominated_convergence (summable_autoCorr_norm ψ ψ s) (fun p ↦ by
      have h1 : Tendsto (fun k ↦ x k p.1.1) atTop (𝓝 (ψ p.1.1)) := by
        simpa using ((Complex.continuous_ofReal.tendsto 1).comp (hsw_lim p.1.1)).mul
          (tendsto_const_nhds (x := ψ p.1.1))
      have h2 : Tendsto (fun k ↦ x k p.1.2) atTop (𝓝 (ψ p.1.2)) := by
        simpa using ((Complex.continuous_ofReal.tendsto 1).comp (hsw_lim p.1.2)).mul
          (tendsto_const_nhds (x := ψ p.1.2))
      exact h1.star.mul h2) (Eventually.of_forall fun k p ↦ by
        change ‖star ((smoothWeight k (r k) p.1.1 : ℂ) * ψ p.1.1) *
          ((smoothWeight k (r k) p.1.2 : ℂ) * ψ p.1.2)‖ ≤ ‖ψ p.1.1‖ * ‖ψ p.1.2‖
        simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hsw k _).1]
        have h1 : smoothWeight k (r k) p.1.1 * ‖ψ p.1.1‖ ≤ ‖ψ p.1.1‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hsw k _).2
        have h2 : smoothWeight k (r k) p.1.2 * ‖ψ p.1.2‖ ≤ ‖ψ p.1.2‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hsw k _).2
        exact mul_le_mul h1 h2 (mul_nonneg (hsw k _).1 (norm_nonneg _)) (norm_nonneg _))
  have hcomb := ((hlim 1).norm.pow 2).add ((hlim q).norm.pow 2)
  rw [autoCorr_self_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖ψ‖),
    show (‖ψ‖ ^ 2) ^ 2 = ‖ψ‖ ^ 4 by ring] at hcomb
  exact le_of_tendsto hcomb (Eventually.of_forall hstep)

/-- **Lower bound**:
$\|\psi\|^4 \le \sum_{n \in \mathbb{N}^+} |(\psi \odot \psi)_n|^2$. -/
theorem norm_sq_le_symProdNorm (ψ : FockSpace)
    (hsum : Summable fun n : ℕ+ ↦ ‖dirichletProd ψ ψ n‖ ^ 2) :
    ‖ψ‖ ^ 4 ≤ ∑' n : ℕ+, ‖dirichletProd ψ ψ n‖ ^ 2 := by
  linarith [norm_pow_four_add_autoCorr_sq_le ψ hsum (show (2 : ℚ) ≠ 1 by norm_num),
    sq_nonneg ‖autoCorr ψ ψ 2‖]

/-- Square-root form of `\label{psidotpsinormsup}`:
$\|\psi\|^2 \le \sqrt{\sum_{n \in \mathbb{N}^+} |(\psi \odot \psi)_n|^2}$. -/
theorem norm_sq_le_sqrt_symProdSqNorm (ψ : FockSpace)
    (hsum : Summable fun n : ℕ+ ↦ ‖dirichletProd ψ ψ n‖ ^ 2) :
    ‖ψ‖ ^ 2 ≤ Real.sqrt (∑' n : ℕ+, ‖dirichletProd ψ ψ n‖ ^ 2) :=
  (Real.le_sqrt (sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)).mpr <| by
    linarith [norm_sq_le_symProdNorm ψ hsum, show (‖ψ‖ ^ 2) ^ 2 = ‖ψ‖ ^ 4 by ring]

theorem autoCorr_eq_zero_of_symProdSqNorm_eq (ψ : FockSpace)
    (hsum : Summable fun n : ℕ+ ↦ ‖dirichletProd ψ ψ n‖ ^ 2)
    (heq : (∑' n : ℕ+, ‖dirichletProd ψ ψ n‖ ^ 2) = ‖ψ‖ ^ 4) {q : ℚ} (hq : q ≠ 1) :
    autoCorr ψ ψ q = 0 :=
  norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [norm_pow_four_add_autoCorr_sq_le ψ hsum hq, sq_nonneg ‖autoCorr ψ ψ q‖]))

theorem symProdSqNorm_smul_ket (c : ℂ) (n : ℕ+) :
    (∑' m : ℕ+, ‖dirichletProd (c • ket n : FockSpace) (c • ket n : FockSpace) m‖ ^ 2) =
      ‖c • ket n‖ ^ 4 := by
  have hdp : dirichletProd (c • ket n : FockSpace) (c • ket n : FockSpace) =
      (c * c) • (ket (n * n) : ℕ+ → ℂ) := by
    ext m
    have h : dirichletProd (ket n : ℕ+ → ℂ) (ket n) m = (ket (n * n) : ℕ+ → ℂ) m :=
      congrFun (dirichletProd_ket n n) m
    have h1 : dirichletProd (c • ket n : FockSpace) (c • ket n : FockSpace) m =
        (c * c) * dirichletProd (ket n : ℕ+ → ℂ) (ket n) m := by
      rw [dirichletProd_fock_apply (c • ket n : FockSpace) (c • ket n) m,
        dirichletProd_fock_apply (ket n) (ket n) m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs
      · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
      · simp
    change _ = (c * c) * ket (n * n) m
    rw [h1, h]
  rw [hdp, tsum_eq_single (n * n)]
  · simp [norm_smul]; ring
  · intro m hm; simp [hm]

end Papers.arxiv_2609_21438
