module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madeline Berezowski, Artur Sowa, Jonas
   Fransson, "Two-site Bose-Hubbard hopping and Schrödinger cat states", arXiv:2605.04598 (v1),
   https://arxiv.org/abs/2605.04598. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The Number-Theoretic Bosonic Fock Space and Creation/Annihilation Operators

This module formalizes Section I of Berezowski, Sowa, and Fransson,
*"Two-site Bose-Hubbard hopping and Schrödinger cat states"* (`arXiv:2605.04598v1`).

In the number-theoretic representation of the bosonic Fock space $\mathbb{H}^\odot \cong
\ell_2(\mathbb{N}_+)$, basis states $|n\rangle$ are indexed by positive integers
$n \in \mathbb{N}_+$ whose prime factorization encodes the occupation numbers at each lattice site
$p$ via the $p$-adic valuation $a_p(n) = v_p(n)$.

## Main declarations

* `Papers.arxiv_2605_04598.FockCore`: the finite-support Fock core $\mathbb{N}_+ \to_0 \mathbb{C}$
  spanned by number states $|n\rangle$.
* `Papers.arxiv_2605_04598.FockHilbert`: the bosonic Fock Hilbert space
  $\ell^2(\mathbb{N}_+, \mathbb{C})$.
* `Papers.arxiv_2605_04598.toHilbert`: the canonical isometric linear embedding of `FockCore`
  into `FockHilbert`.
* `Papers.arxiv_2605_04598.annihilOp`, `Papers.arxiv_2605_04598.createOp`: the bosonic lowering
  operator $\hat{a}_p$ and creation operator $\hat{a}_p^\dagger$ for site $p$.
* `Papers.arxiv_2605_04598.annihilOp_createOp_commutator`,
  `Papers.arxiv_2605_04598.annihilOp_commutator`,
  `Papers.arxiv_2605_04598.createOp_commutator`: the Bosonic Canonical Commutation Relations
  $[\hat{a}_p, \hat{a}_q^\dagger] = \delta_{p,q}$ and
  $[\hat{a}_p, \hat{a}_q] = [\hat{a}_p^\dagger, \hat{a}_q^\dagger] = 0$.
* `Papers.arxiv_2605_04598.numberOp`, `Papers.arxiv_2605_04598.boseHubbardTruncatedH`: the site
  number operators $\hat{N}_p = \hat{a}_p^\dagger \hat{a}_p$ and truncated $M$-site Bose-Hubbard
  Hamiltonian.
-/

public section

namespace Papers.arxiv_2605_04598

open scoped ENNReal BigOperators ComplexOrder InnerProductSpace
open Complex

/-! ## Section I: The Bosonic Fock Space and Creation/Annihilation Operators -/

/-- Construct a positive natural number `ℕ+` without exposing `Subtype` projections. -/
def mkPNat (n : ℕ) (h : 0 < n) : ℕ+ :=
  ⟨n, h⟩

@[simp]
lemma coe_mkPNat (n : ℕ) (h : 0 < n) : ((mkPNat n h : ℕ+) : ℕ) = n := by rfl

@[simp]
lemma mkPNat_eq_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    mkPNat m hm = mkPNat n hn ↔ m = n := by
  constructor
  · intro h
    exact congr_arg PNat.val h
  · intro h
    exact PNat.eq h

private lemma padicValNat_mul {p a b : ℕ} [Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
  exact Nat.multiplicity_mul ha hb

private lemma Nat.Prime.multiplicity_self {p : ℕ} (hp : 1 < p) :
    padicValNat p p = 1 := by
  rw [Nat.padicValNat_def]
  exact Nat.multiplicity_self hp

private lemma one_le_padicValNat_of_dvd {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) (hdvd : p ∣ n) :
    1 ≤ padicValNat p n := by
  have hp : p.Prime := Fact.out
  rcases hdvd with ⟨k, rfl⟩
  have hk : k ≠ 0 := right_ne_zero_of_mul hn
  rw [padicValNat_mul hp.ne_zero hk, Nat.Prime.multiplicity_self hp.one_lt]
  omega

private lemma padicValNat_div_of_dvd {p n : ℕ} [Fact p.Prime] (hdvd : p ∣ n) :
    padicValNat p (n / p) = padicValNat p n - 1 := by
  have hp : p.Prime := Fact.out
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_div_of_dvd hdvd,
    Nat.multiplicity_self hp.one_lt]

private lemma padicValNat_eq_zero_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) :
    padicValNat p n = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd h

/-- The finite-support core of the number-theoretic bosonic Fock space, consisting of finite
$\mathbb{C}$-linear combinations of basis states $|n\rangle$ indexed by $n \in \mathbb{N}_+$. -/
abbrev FockCore : Type := ℕ+ →₀ ℂ

/-- The complete bosonic Fock Hilbert space
$\mathbb{H}^\odot \cong \ell^2(\mathbb{N}_+, \mathbb{C})$. -/
abbrev FockHilbert : Type := lp (fun _ : ℕ+ => ℂ) 2

/-- The Fock number basis ket $|n\rangle \in \mathrm{FockCore}$ for $n \in \mathbb{N}_+$. -/
noncomputable def ket (n : ℕ+) : FockCore :=
  Finsupp.single n 1

lemma ket_def (n : ℕ+) : ket n = Finsupp.single n 1 := by rfl

@[simp]
lemma ket_apply (n m : ℕ+) : ket n m = if n = m then 1 else 0 := by
  simp [ket, Finsupp.single_apply]

@[simp]
lemma ket_ne_zero (n : ℕ+) : ket n ≠ 0 := by
  intro h
  have h1 : ket n n = 0 := by simp [h]
  simp at h1

lemma end_ext_ket {S T : Module.End ℂ FockCore}
    (h : ∀ n : ℕ+, S (ket n) = T (ket n)) : S = T := by
  ext n : 2
  simpa [ket_def] using h n

/-- The Fock number basis ket $|n\rangle \in \mathrm{FockHilbert}$ in $\ell^2(\mathbb{N}_+)$. -/
noncomputable def ketHilbert (n : ℕ+) : FockHilbert :=
  lp.single 2 n (1 : ℂ)

lemma ketHilbert_def (n : ℕ+) : ketHilbert n = lp.single 2 n (1 : ℂ) := by rfl

@[simp]
lemma ketHilbert_apply (n m : ℕ+) : (ketHilbert n : ℕ+ → ℂ) m = if m = n then 1 else 0 := by
  rw [ketHilbert, lp.single_apply]
  by_cases h : m = n <;> simp [h]

/-- The canonical linear embedding of `FockCore` into the Hilbert space `FockHilbert`. -/
noncomputable def toHilbert : FockCore →ₗ[ℂ] FockHilbert :=
  Finsupp.linearCombination ℂ ketHilbert

lemma toHilbert_def : toHilbert = Finsupp.linearCombination ℂ ketHilbert := by rfl

@[simp]
lemma toHilbert_ket (n : ℕ+) : toHilbert (ket n) = ketHilbert n := by
  simp [toHilbert, ket]

@[simp]
lemma toHilbert_single (n : ℕ+) (c : ℂ) : toHilbert (Finsupp.single n c) = c • ketHilbert n := by
  simp [toHilbert]

@[simp]
lemma toHilbert_apply (u : FockCore) (n : ℕ+) : (toHilbert u : ℕ+ → ℂ) n = u n := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single m c =>
    rw [toHilbert_single, Finsupp.single_apply]
    change (c • (ketHilbert m : ℕ+ → ℂ)) n = if m = n then c else 0
    rw [Pi.smul_apply, ketHilbert_apply]
    by_cases h : n = m <;> simp [h, eq_comm]

lemma toHilbert_injective : Function.Injective toHilbert := by
  intro u v h
  ext n
  have hn := congr_arg (fun x : FockHilbert => (x : ℕ+ → ℂ) n) h
  simpa using hn

@[simp]
lemma inner_ketHilbert (n m : ℕ+) :
    ⟪ketHilbert n, ketHilbert m⟫_ℂ = if n = m then 1 else 0 := by
  rw [ketHilbert_def n, lp.inner_single_left]
  simp [ketHilbert_apply]

@[simp]
lemma inner_ketHilbert_toHilbert (n : ℕ+) (u : FockCore) :
    ⟪ketHilbert n, toHilbert u⟫_ℂ = u n := by
  rw [ketHilbert_def n, lp.inner_single_left]
  simp

@[simp]
lemma inner_toHilbert_ketHilbert (u : FockCore) (n : ℕ+) :
    ⟪toHilbert u, ketHilbert n⟫_ℂ = starRingEnd ℂ (u n) := by
  rw [ketHilbert_def n, lp.inner_single_right]
  simp

lemma ext_toHilbert_inner_ket {u v : FockCore}
    (h : ∀ n : ℕ+, ⟪toHilbert (ket n), toHilbert u⟫_ℂ = ⟪toHilbert (ket n), toHilbert v⟫_ℂ) :
    u = v := by
  ext n
  simpa using h n

lemma inner_toHilbert (u v : FockCore) :
    ⟪toHilbert u, toHilbert v⟫_ℂ = ∑ n ∈ u.support, starRingEnd ℂ (u n) * v n := by
  change ⟪toHilbert u, toHilbert v⟫_ℂ = u.sum (fun n c => starRingEnd ℂ c * v n)
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add, inner_add_left, hf₁, hf₂,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])]
  | single n c =>
    rw [toHilbert_single, inner_smul_left, inner_ketHilbert_toHilbert,
      Finsupp.sum_single_index (by simp)]

/-- The multiplicity $a_p(n) = v_p(n)$ of a prime $p$ in the prime decomposition of $n$. -/
def primeMultiplicity (p : ℕ) (n : ℕ+) : ℕ :=
  padicValNat p n

lemma primeMultiplicity_def (p : ℕ) (n : ℕ+) :
    primeMultiplicity p n = padicValNat p n := by rfl

/-- Action of the bosonic lowering operator $\hat{a}_p$ on a basis ket $|n\rangle$:
$\hat{a}_p |n\rangle = \sqrt{a_p(n)} |n / p\rangle$ when $p \mid n$ and $p > 0$,
and $0$ otherwise. -/
noncomputable def annihilKet (p : ℕ) (n : ℕ+) : FockCore :=
  if h : p ∣ (n : ℕ) ∧ 0 < p then
    ((Real.sqrt (padicValNat p n : ℝ) : ℝ) : ℂ) •
      ket (mkPNat ((n : ℕ) / p) (Nat.div_pos (Nat.le_of_dvd n.pos h.1) h.2))
  else 0

/-- The bosonic lowering (annihilation) operator $\hat{a}_p$ on `FockCore`. -/
noncomputable def annihilOp (p : ℕ) : Module.End ℂ FockCore :=
  Finsupp.lsum ℂ fun n => LinearMap.toSpanSingleton ℂ FockCore (annihilKet p n)

lemma annihilOp_def (p : ℕ) :
    annihilOp p =
      Finsupp.lsum ℂ fun n => LinearMap.toSpanSingleton ℂ FockCore (annihilKet p n) := by rfl

@[simp]
lemma annihilOp_ket (p : ℕ) (n : ℕ+) : annihilOp p (ket n) = annihilKet p n := by
  simp [annihilOp, ket]

@[simp]
lemma annihilOp_single (p : ℕ) (n : ℕ+) (c : ℂ) :
    annihilOp p (Finsupp.single n c) = c • annihilKet p n := by
  simp [annihilOp]

/-- Action of the bosonic creation operator $\hat{a}_p^\dagger$ on a basis ket $|n\rangle$:
$\hat{a}_p^\dagger |n\rangle = \sqrt{a_p(n) + 1} |n p\rangle$ for $p > 0$. -/
noncomputable def createKet (p : ℕ) (n : ℕ+) : FockCore :=
  if hp : 0 < p then
    ((Real.sqrt ((padicValNat p n : ℝ) + 1) : ℝ) : ℂ) •
      ket (mkPNat ((n : ℕ) * p) (Nat.mul_pos n.pos hp))
  else 0

/-- The bosonic creation operator $\hat{a}_p^\dagger$ on `FockCore`. -/
noncomputable def createOp (p : ℕ) : Module.End ℂ FockCore :=
  Finsupp.lsum ℂ fun n => LinearMap.toSpanSingleton ℂ FockCore (createKet p n)

lemma createOp_def (p : ℕ) :
    createOp p =
      Finsupp.lsum ℂ fun n => LinearMap.toSpanSingleton ℂ FockCore (createKet p n) := by rfl

@[simp]
lemma createOp_ket (p : ℕ) (n : ℕ+) : createOp p (ket n) = createKet p n := by
  simp [createOp, ket]

@[simp]
lemma createOp_single (p : ℕ) (n : ℕ+) (c : ℂ) :
    createOp p (Finsupp.single n c) = c • createKet p n := by
  simp [createOp]

lemma createOp_ket_of_pos {p : ℕ} (hp : 0 < p) (n : ℕ+) :
    createOp p (ket n) =
      ((Real.sqrt ((padicValNat p n : ℝ) + 1) : ℝ) : ℂ) •
        ket (mkPNat ((n : ℕ) * p) (Nat.mul_pos n.pos hp)) := by
  simp [createKet, hp]

lemma annihilOp_ket_of_dvd {p : ℕ} (hp : 0 < p) (n : ℕ+) (hdvd : p ∣ (n : ℕ)) :
    annihilOp p (ket n) =
      ((Real.sqrt (padicValNat p n : ℝ) : ℝ) : ℂ) •
        ket (mkPNat ((n : ℕ) / p) (Nat.div_pos (Nat.le_of_dvd n.pos hdvd) hp)) := by
  have h : p ∣ (n : ℕ) ∧ 0 < p := ⟨hdvd, hp⟩
  simp [annihilKet, h]

lemma annihilOp_ket_of_not_dvd (p : ℕ) (n : ℕ+) (hndvd : ¬ p ∣ (n : ℕ)) :
    annihilOp p (ket n) = 0 := by
  simp [annihilKet, hndvd]

lemma annihilOp_createOp_ket (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    annihilOp p (createOp p (ket n)) = ((padicValNat p n : ℂ) + 1) • ket n := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  rw [createOp_ket_of_pos hp_pos, map_smul]
  let np : ℕ+ := mkPNat ((n : ℕ) * p) (Nat.mul_pos n.pos hp_pos)
  have hdvd : p ∣ (np : ℕ) := dvd_mul_left p (n : ℕ)
  rw [annihilOp_ket_of_dvd hp_pos np hdvd, smul_smul]
  have hval : padicValNat p (np : ℕ) = padicValNat p n + 1 := by
    change padicValNat p ((n : ℕ) * p) = padicValNat p n + 1
    rw [padicValNat_mul n.ne_zero hp_prime.ne_zero, Nat.Prime.multiplicity_self hp_prime.one_lt]
  have hdiv :
      mkPNat ((np : ℕ) / p) (Nat.div_pos (Nat.le_of_dvd np.pos hdvd) hp_pos) = n := by
    apply PNat.eq
    rw [coe_mkPNat]
    exact Nat.mul_div_cancel (n : ℕ) hp_pos
  rw [hval, hdiv]
  push_cast
  have hnn : 0 ≤ (padicValNat p n : ℝ) + 1 := by positivity
  rw [← ofReal_mul, Real.mul_self_sqrt hnn]
  push_cast
  rfl

lemma createOp_annihilOp_ket (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    createOp p (annihilOp p (ket n)) = (padicValNat p n : ℂ) • ket n := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  by_cases hdvd : p ∣ (n : ℕ)
  · rw [annihilOp_ket_of_dvd hp_pos n hdvd, map_smul]
    let ndiv : ℕ+ := mkPNat ((n : ℕ) / p) (Nat.div_pos (Nat.le_of_dvd n.pos hdvd) hp_pos)
    rw [createOp_ket_of_pos hp_pos ndiv, smul_smul]
    have hval_pos : 1 ≤ padicValNat p n :=
      one_le_padicValNat_of_dvd n.ne_zero hdvd
    have hval : padicValNat p (ndiv : ℕ) = padicValNat p n - 1 :=
      padicValNat_div_of_dvd hdvd
    have hval_add : (padicValNat p (ndiv : ℕ) : ℝ) + 1 = (padicValNat p n : ℝ) := by
      rw [hval, Nat.cast_sub hval_pos]
      ring
    have hmul :
        mkPNat ((ndiv : ℕ) * p) (Nat.mul_pos ndiv.pos hp_pos) = n := by
      apply PNat.eq
      rw [coe_mkPNat]
      exact Nat.div_mul_cancel hdvd
    rw [hval_add, hmul]
    have hnn : 0 ≤ (padicValNat p n : ℝ) := Nat.cast_nonneg _
    rw [← ofReal_mul, Real.mul_self_sqrt hnn]
    push_cast
    rfl
  · rw [annihilOp_ket_of_not_dvd p n hdvd, map_zero]
    have hval0 : padicValNat p n = 0 := padicValNat_eq_zero_of_not_dvd hdvd
    simp [hval0]

/-- Creation and annihilation operators at the same prime site $p$ are formal adjoints with
respect to the Fock inner product on `FockHilbert`. -/
theorem inner_createOp_left (p : ℕ) [Fact p.Prime] (u v : FockCore) :
    ⟪toHilbert (createOp p u), toHilbert v⟫_ℂ =
      ⟪toHilbert u, toHilbert (annihilOp p v)⟫_ℂ := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add, map_add, map_add, inner_add_left, inner_add_left, hf₁, hf₂]
  | single n c =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ hg₁ hg₂ =>
      rw [map_add, map_add, map_add, inner_add_right, inner_add_right, hg₁, hg₂]
    | single m d =>
      rw [createOp_single, annihilOp_single, map_smul, map_smul, toHilbert_single,
        toHilbert_single, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      have hc : createKet p n =
          ((Real.sqrt ((padicValNat p n : ℝ) + 1) : ℝ) : ℂ) •
            ket (mkPNat ((n : ℕ) * p) (Nat.mul_pos n.pos hp_pos)) := by
        simp [createKet, hp_pos]
      rw [hc, map_smul, inner_smul_left, toHilbert_ket]
      by_cases hdvd : p ∣ (m : ℕ)
      · have ha : annihilKet p m =
            ((Real.sqrt (padicValNat p m : ℝ) : ℝ) : ℂ) •
              ket (mkPNat ((m : ℕ) / p) (Nat.div_pos (Nat.le_of_dvd m.pos hdvd) hp_pos)) := by
          have h : p ∣ (m : ℕ) ∧ 0 < p := ⟨hdvd, hp_pos⟩
          simp [annihilKet, h]
        rw [ha, map_smul, inner_smul_right, toHilbert_ket, inner_ketHilbert, inner_ketHilbert]
        by_cases hnm : mkPNat ((n : ℕ) * p) (Nat.mul_pos n.pos hp_pos) = m
        · have hmn : n = mkPNat ((m : ℕ) / p) (Nat.div_pos (Nat.le_of_dvd m.pos hdvd) hp_pos) := by
            apply PNat.eq
            rw [coe_mkPNat]
            have h1 : (n : ℕ) * p = (m : ℕ) := congr_arg PNat.val hnm
            rw [← h1, Nat.mul_div_cancel _ hp_pos]
          have hval : (padicValNat p m : ℝ) = (padicValNat p n : ℝ) + 1 := by
            have h1 : (m : ℕ) = (n : ℕ) * p := (congr_arg PNat.val hnm).symm
            rw [h1, padicValNat_mul n.ne_zero hp_prime.ne_zero,
              Nat.Prime.multiplicity_self hp_prime.one_lt]
            push_cast
            ring
          simp [hnm, ← hmn, hval]
        · have hmn : n ≠ mkPNat ((m : ℕ) / p) (Nat.div_pos (Nat.le_of_dvd m.pos hdvd) hp_pos) := by
            intro h
            apply hnm
            apply PNat.eq
            rw [coe_mkPNat]
            have h1 : (n : ℕ) = (m : ℕ) / p := congr_arg PNat.val h
            rw [h1, Nat.div_mul_cancel hdvd]
          simp [hnm, hmn]
      · have ha : annihilKet p m = 0 := by simp [annihilKet, hdvd]
        have hnm : mkPNat ((n : ℕ) * p) (Nat.mul_pos n.pos hp_pos) ≠ m := by
          intro h
          apply hdvd
          have h1 : (n : ℕ) * p = (m : ℕ) := congr_arg PNat.val h
          exact ⟨n, by linarith⟩
        simp [ha, hnm]

theorem inner_annihilOp_left (p : ℕ) [Fact p.Prime] (u v : FockCore) :
    ⟪toHilbert (annihilOp p u), toHilbert v⟫_ℂ =
      ⟪toHilbert u, toHilbert (createOp p v)⟫_ℂ := by
  rw [← inner_conj_symm (toHilbert (annihilOp p u)) (toHilbert v),
    ← inner_createOp_left p v u, inner_conj_symm]

lemma annihilOp_createOp_ket_of_ne (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (n : ℕ+) :
    annihilOp p (createOp q (ket n)) = createOp q (annihilOp p (ket n)) := by
  have hp_prime : p.Prime := Fact.out
  have hq_prime : q.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hq_pos : 0 < q := hq_prime.pos
  have hp_not_dvd_q : ¬ p ∣ q := fun h =>
    hpq ((Nat.dvd_prime hq_prime).mp h |>.resolve_left hp_prime.ne_one)
  have hq_not_dvd_p : ¬ q ∣ p := fun h =>
    hpq ((Nat.dvd_prime hp_prime).mp h |>.resolve_left hq_prime.ne_one).symm
  rw [createOp_ket_of_pos hq_pos, map_smul]
  let nq : ℕ+ := mkPNat ((n : ℕ) * q) (Nat.mul_pos n.pos hq_pos)
  have hval_q_np : padicValNat p (nq : ℕ) = padicValNat p n := by
    change padicValNat p ((n : ℕ) * q) = padicValNat p n
    rw [padicValNat_mul n.ne_zero hq_prime.ne_zero]
    have h0 : padicValNat p q = 0 := padicValNat_eq_zero_of_not_dvd hp_not_dvd_q
    omega
  by_cases hdvd : p ∣ (n : ℕ)
  · have hdvd_nq : p ∣ (nq : ℕ) := dvd_mul_of_dvd_left hdvd q
    let ndiv : ℕ+ := mkPNat ((n : ℕ) / p) (Nat.div_pos (Nat.le_of_dvd n.pos hdvd) hp_pos)
    rw [annihilOp_ket_of_dvd hp_pos nq hdvd_nq, annihilOp_ket_of_dvd hp_pos n hdvd,
      map_smul, createOp_ket_of_pos hq_pos ndiv, smul_smul, smul_smul, hval_q_np]
    have hval_q_div : padicValNat q (ndiv : ℕ) = padicValNat q n := by
      have h_eq : (n : ℕ) = (ndiv : ℕ) * p := (Nat.div_mul_cancel hdvd).symm
      conv_rhs => rw [h_eq]
      rw [padicValNat_mul ndiv.ne_zero hp_prime.ne_zero]
      have h0 : padicValNat q p = 0 := padicValNat_eq_zero_of_not_dvd hq_not_dvd_p
      omega
    have hket_eq :
        mkPNat ((nq : ℕ) / p) (Nat.div_pos (Nat.le_of_dvd nq.pos hdvd_nq) hp_pos) =
        mkPNat ((ndiv : ℕ) * q) (Nat.mul_pos ndiv.pos hq_pos) := by
      apply PNat.eq
      rw [coe_mkPNat, coe_mkPNat]
      exact Nat.mul_div_right_comm hdvd q
    rw [hval_q_div, hket_eq, mul_comm]
  · have hndvd_nq : ¬ p ∣ (nq : ℕ) := by
      intro h
      rcases hp_prime.dvd_mul.mp h with h1 | h2
      · exact hdvd h1
      · exact hp_not_dvd_q h2
    rw [annihilOp_ket_of_not_dvd p nq hndvd_nq, annihilOp_ket_of_not_dvd p n hdvd,
      smul_zero, map_zero]

/-- **Bosonic Canonical Commutation Relation** $[\hat{a}_p, \hat{a}_q^\dagger] = \delta_{p,q}$
for all primes $p$ and $q$. -/
theorem annihilOp_createOp_commutator (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    ⁅annihilOp p, createOp q⁆ = if p = q then 1 else 0 := by
  apply end_ext_ket
  intro n
  change annihilOp p (createOp q (ket n)) - createOp q (annihilOp p (ket n)) =
    (if p = q then (1 : Module.End ℂ FockCore) else 0) (ket n)
  by_cases hpq : p = q
  · subst hpq
    rw [ite_eq_left rfl, annihilOp_createOp_ket, createOp_annihilOp_ket, add_smul, one_smul,
      add_sub_cancel_left]
    rfl
  · rw [ite_eq_right hpq, annihilOp_createOp_ket_of_ne p q hpq, sub_self]
    rfl

/-- **Bosonic Canonical Commutation Relation** $[\hat{a}_p^\dagger, \hat{a}_q^\dagger] = 0$
for all primes $p$ and $q$. -/
theorem createOp_commutator (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    ⁅createOp p, createOp q⁆ = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hq_prime : q.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hq_pos : 0 < q := hq_prime.pos
  apply end_ext_ket
  intro n
  change createOp p (createOp q (ket n)) - createOp q (createOp p (ket n)) = 0
  rw [sub_eq_zero]
  by_cases hpq : p = q
  · subst hpq; rfl
  · have hp_not_dvd_q : ¬ p ∣ q := fun h =>
      hpq ((Nat.dvd_prime hq_prime).mp h |>.resolve_left hp_prime.ne_one)
    have hq_not_dvd_p : ¬ q ∣ p := fun h =>
      hpq ((Nat.dvd_prime hp_prime).mp h |>.resolve_left hq_prime.ne_one).symm
    let nq : ℕ+ := mkPNat ((n : ℕ) * q) (Nat.mul_pos n.pos hq_pos)
    let np : ℕ+ := mkPNat ((n : ℕ) * p) (Nat.mul_pos n.pos hp_pos)
    rw [createOp_ket_of_pos hq_pos n, map_smul, createOp_ket_of_pos hp_pos nq,
      createOp_ket_of_pos hp_pos n, map_smul, createOp_ket_of_pos hq_pos np, smul_smul, smul_smul]
    have hval_p : padicValNat p (nq : ℕ) = padicValNat p n := by
      change padicValNat p ((n : ℕ) * q) = padicValNat p n
      rw [padicValNat_mul n.ne_zero hq_prime.ne_zero]
      have h0 : padicValNat p q = 0 := padicValNat_eq_zero_of_not_dvd hp_not_dvd_q
      omega
    have hval_q : padicValNat q (np : ℕ) = padicValNat q n := by
      change padicValNat q ((n : ℕ) * p) = padicValNat q n
      rw [padicValNat_mul n.ne_zero hp_prime.ne_zero]
      have h0 : padicValNat q p = 0 := padicValNat_eq_zero_of_not_dvd hq_not_dvd_p
      omega
    have hket :
        mkPNat ((nq : ℕ) * p) (Nat.mul_pos nq.pos hp_pos) =
        mkPNat ((np : ℕ) * q) (Nat.mul_pos np.pos hq_pos) := by
      apply PNat.eq
      change (n : ℕ) * q * p = (n : ℕ) * p * q
      ring
    rw [hval_p, hval_q, hket, mul_comm]

theorem createOp_mul_comm (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    createOp p * createOp q = createOp q * createOp p :=
  sub_eq_zero.mp (createOp_commutator p q)

/-- **Bosonic Canonical Commutation Relation** $[\hat{a}_p, \hat{a}_q] = 0$
for all primes $p$ and $q$. -/
theorem annihilOp_commutator (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    ⁅annihilOp p, annihilOp q⁆ = 0 := by
  apply end_ext_ket
  intro n
  change annihilOp p (annihilOp q (ket n)) - annihilOp q (annihilOp p (ket n)) = 0
  rw [sub_eq_zero]
  apply ext_toHilbert_inner_ket
  intro m
  rw [← inner_createOp_left, ← inner_createOp_left, ← inner_createOp_left, ← inner_createOp_left]
  have hcomm := congr_arg (fun T : Module.End ℂ FockCore => T (ket m)) (createOp_mul_comm q p)
  exact congr_arg (fun u => ⟪toHilbert u, toHilbert (ket n)⟫_ℂ) hcomm

theorem annihilOp_mul_comm (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    annihilOp p * annihilOp q = annihilOp q * annihilOp p :=
  sub_eq_zero.mp (annihilOp_commutator p q)

/-- The site number operator $\hat{N}_p = \hat{a}_p^\dagger \hat{a}_p$. -/
noncomputable def numberOp (p : ℕ) : Module.End ℂ FockCore :=
  createOp p * annihilOp p

lemma numberOp_def (p : ℕ) : numberOp p = createOp p * annihilOp p := by rfl

@[simp]
lemma numberOp_ket (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    numberOp p (ket n) = (padicValNat p n : ℂ) • ket n :=
  createOp_annihilOp_ket p n

/-- The truncated $M$-site Bose-Hubbard Hamiltonian
$\sum_{n=1}^M \left(\frac{U}{2}\hat{N}_{p_n}(\hat{N}_{p_n}-1) - \mu\hat{N}_{p_n} -
t(\hat{a}_{p_n}^\dagger\hat{a}_{p_{n+1}} + \hat{a}_{p_{n+1}}^\dagger\hat{a}_{p_n})\right)$. -/
noncomputable def boseHubbardTruncatedH (pSeq : ℕ → ℕ) (U μ t : ℂ) (M : ℕ) :
    Module.End ℂ FockCore :=
  ∑ n ∈ Finset.Icc 1 M,
    ((U / 2) • (numberOp (pSeq n) * (numberOp (pSeq n) - 1)) -
      μ • numberOp (pSeq n) -
      t • (createOp (pSeq n) * annihilOp (pSeq (n + 1)) +
        createOp (pSeq (n + 1)) * annihilOp (pSeq n)))

end Papers.arxiv_2605_04598
