module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski., Piotr Krasoń,
   "Duality for t- modules: The Difficult Cases", arXiv:2606.14399,
   https://arxiv.org/abs/2606.14399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14399.Defs

/-!
# Dual Structure of Drinfeld and Triangular $t$-Modules

Implements Section 4 (Algorithms 1–2) of `arXiv:2606.14399`: `quotModDrinfeld`, `remModDrinfeld`,
`dualDrinfeld_representsDual`, `dualBideriv`, `dualTriangular`, `dualBideriv_eval_spec`,
`dualTriangular_representsDual`, and `CartierNishi.ofEquiv`.

## Source correspondence
* `DDC.tex:395-524`: `remModDrinfeld`, `dualDrinfeld_representsDual`, `dualBideriv`,
  `dualTriangular`, `dualTriangular_representsDual`.
* `DDC.tex:545`: `dualBideriv_eq_zero_of_ne_last`.
-/

public section
noncomputable section
namespace Papers.arxiv_2606_14399
open Matrix DrinfeldModular TauCeti.OreExtension
universe u v w

private abbrev FSP (F : Type u) (R : Type w) [Field F] [Fintype F] [CommRing R] [Algebra F R] :=
  FrobeniusSkewPoly F R
private abbrev bcPoly (F : Type u) (K : Type v) (L : Type w) [Field F] [Fintype F] [CommRing K]
    [Algebra F K] [CommRing L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] :
    FSP F K →ₐ[F] FSP F L := baseChangeAlgHom F K (Algebra.algHom F K L)
private lemma fsp_ext {F : Type u} {R : Type w} [Field F] [Fintype F] [CommRing R] [Algebra F R]
    {p q : FSP F R} (h : ∀ n, p.coeff n = q.coeff n) : p = q := TauCeti.OreExtension.ext h
private def pfv (F : Type u) (L : Type w) [Field F] [Fintype F] [Field L] [Algebra F L]
    (m : ℕ) : (Fin m → L) →ₗ[F] FSP F L where
  toFun v := ∑ i : Fin m, C (v i) * X ^ (i.1 + 1)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, C_mul_X_pow_eq_monomial,
      smul_monomial]
private lemma coeff_pfv {F : Type u} {L : Type w} [Field F] [Fintype F] [Field L] [Algebra F L]
    {m : ℕ} (v : Fin m → L) (n : ℕ) :
    (pfv F L m v).coeff n = if h : 0 < n ∧ n - 1 < m then v ⟨n - 1, h.2⟩ else 0 := by
  change (∑ i : Fin m, C (v i) * (X : FSP F L) ^ (i.1 + 1)).coeff n = _
  rw [finsetSum_coeff]; simp_rw [C_mul_X_pow_eq_monomial, coeff_monomial]; split_ifs with hn
  · rw [Finset.sum_eq_single ⟨n - 1, hn.2⟩ (fun _ _ hi ↦ by
      split_ifs <;> [exact absurd (Fin.ext (by dsimp; omega)) hi; rfl])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [Nat.sub_add_cancel hn.1]
  · exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> first | omega | rfl
private lemma diffConst_pfv {F : Type u} {L : Type w} [Field F] [Fintype F] [Field L] [Algebra F L]
    {m : ℕ} (v : Fin m → L) : diffConstAlgHom F L (pfv F L m v) = 0 := by
  rw [diffConstAlgHom_eq_coeff_zero, coeff_pfv]; simp
private lemma natDegree_pfv_lt {F : Type u} {L : Type w} [Field F] [Fintype F] [Field L]
    [Algebra F L] {m : ℕ} (v : Fin m → L) : (pfv F L m v).natDegree < m + 1 :=
  Nat.lt_succ_of_le (natDegree_le_iff.mpr fun _ _ ↦ by
    rw [coeff_pfv]; split_ifs <;> first | omega | rfl)

/-! ### 1. Right-Reduction Modulo a Drinfeld Module and Vector Helpers -/

section DrinfeldReduce
variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]
private abbrev DerZ {θ : K} {d : ℕ} (Φ : TModule F K θ d) (L : Type w) [Field L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] := derZeroSubmodule (Φ.baseChange (Algebra.algHom F K L))
  (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule
private abbrev ExtZ {θ : K} {d : ℕ} (Φ : TModule F K θ d) (L : Type w) [Field L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] := ExtZeroOne (Φ.baseChange (Algebra.algHom F K L))
  (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule
omit [Fintype F] in private lemma algHom_eq (L : Type w) [CommRing L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (a : K) : algebraMap K L a = (Algebra.algHom F K L) a := rfl
private lemma eval_C_mul (L : Type w) [CommRing L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (a : K) (p : FSP F K) (x : L) :
    evalLinearHom F K L (C a * p) x = (Algebra.algHom F K L) a * evalLinearHom F K L p x := by
  rw [map_mul, mul_apply_eq_comp, evalLinearHom_C]; rfl
private lemma eval_ite (L : Type w) [CommRing L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (P : Prop) [Decidable P] (p : FSP F K) (x : L) :
    evalLinearHom F K L (if P then p else 0) x = if P then evalLinearHom F K L p x else 0 := by
  split_ifs <;> simp
private lemma algMap_frob (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (k : ℕ) (a : K) : (Algebra.algHom F K L) (frobPow F K k a) =
      frobPow F L k ((Algebra.algHom F K L) a) := by rw [frobPow_apply, frobPow_apply, map_pow]
private lemma coeff_X_pow_mul {L : Type w} [Field L] [Algebra F L] (k : ℕ) (p : FSP F L)
    (n : ℕ) : (X ^ k * p).coeff n = if k ≤ n then frobPow F L k (p.coeff (n - k)) else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc]; cases n with
    | zero => simp [coeff_X_mul_zero]
    | succ m => rw [coeff_X_mul_succ, ih m]; simp [frobPow_add, frobPow_one,
        Nat.succ_sub_succ_eq_sub, FiniteField.frobeniusAlgHom_apply, Nat.card_eq_fintype_card]
private lemma bc_rank_lc {θ : K} (ψ : DrinfeldModule F K θ) {L : Type w} [Field L] [Algebra F L]
    (f : K →ₐ[F] L) (hpos : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree) :
    (ψ.baseChange f hpos).rank = ψ.rank ∧ (ψ.baseChange f hpos).leadCoeff = f ψ.leadCoeff :=
  ⟨by rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
      ← ψ.rank_def], by rw [DrinfeldModule.leadCoeff_def, DrinfeldModule.baseChange_atT,
      leadingCoeff_def, natDegree_baseChangeAlgHom, coeff_baseChangeAlgHom, ← leadingCoeff_def,
      ← ψ.leadCoeff_def]⟩
private lemma reduce_uniq {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    {p u₁ u₂ r₁ r₂ : FSP F K} (hr₁ : r₁.natDegree < ψ.rank) (hr₂ : r₂.natDegree < ψ.rank)
    (h₁ : p = (u₁ * ψ.atT - (C θ + X) * u₁) + r₁)
    (h₂ : p = (u₂ * ψ.atT - (C θ + X) * u₂) + r₂) : u₁ = u₂ ∧ r₁ = r₂ := by
  let d := u₁ - u₂
  have hu_eq : d * ψ.atT - (C θ + X) * d = r₂ - r₁ := by
    rw [show d * ψ.atT - (C θ + X) * d = (u₁ * ψ.atT - (C θ + X) * u₁) -
      (u₂ * ψ.atT - (C θ + X) * u₂) by dsimp [d]; rw [sub_mul, mul_sub]; abel,
      eq_sub_of_add_eq h₁.symm, eq_sub_of_add_eq h₂.symm]; abel
  have hu : d = 0 := by_contra fun hne ↦ by
    have ha : (d * ψ.atT).natDegree = d.natDegree + ψ.rank :=
      ψ.rank_def ▸ natDegree_mul_of_ne_zero hne ψ.atT_ne_zero
    have hb : ((C θ + X) * d).natDegree ≤ 1 + d.natDegree := (natDegree_mul_le _ _).trans
      (Nat.add_le_add_right ((natDegree_add_le _ _).trans (max_le (by simp) (by simp))) _)
    have hle : (d * ψ.atT).natDegree ≤ (d * ψ.atT - (C θ + X) * d).natDegree :=
      le_natDegree_of_ne_zero <| by
        rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (p := (C θ + X) * d) (by omega), sub_zero,
          ← leadingCoeff_def]
        exact leadingCoeff_eq_zero.not.mpr (skew_mul_ne_zero hne ψ.atT_ne_zero)
    have hlt := (natDegree_sub_le r₂ r₁).trans_lt (max_lt hr₂ hr₁); rw [hu_eq] at hle; omega
  obtain rfl : u₁ = u₂ := sub_eq_zero.mp hu; exact ⟨rfl, add_left_cancel (h₁.symm.trans h₂)⟩
private lemma exists_reduce {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank) (p : FSP F K) :
    ∃ u r : FSP F K, p = (u * ψ.atT - (C θ + X) * u) + r ∧ r.natDegree < ψ.rank := by
  suffices h : ∀ n (q : FSP F K), q.natDegree ≤ n → ∃ u r : FSP F K,
      q = (u * ψ.atT - (C θ + X) * u) + r ∧ r.natDegree < ψ.rank from h p.natDegree p le_rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro q hqn; by_cases hlt : q.natDegree < ψ.rank; · exact ⟨0, q, by simp, hlt⟩
    by_cases hqd : q.natDegree < n; · exact ih q.natDegree hqd q le_rfl
    have hq_eq : q.natDegree = n := le_antisymm hqn (not_lt.mp hqd)
    let k := n - ψ.rank; have hk : k + ψ.rank = n := Nat.sub_add_cancel (by omega)
    have hfp : frobPow F K k ψ.leadCoeff ≠ 0 :=
      frobPow_apply F K k ψ.leadCoeff ▸ pow_ne_zero _ (DrinfeldModule.leadCoeff_ne_zero F K ψ)
    let term : FSP F K := monomial k (q.leadingCoeff / frobPow F K k ψ.leadCoeff)
    have htl : term.natDegree ≤ k := natDegree_monomial_le k _
    have hml : (term * ψ.atT).natDegree ≤ n :=
      (natDegree_mul_le term ψ.atT).trans (by rw [← ψ.rank_def]; omega)
    have hcd : (C θ + (X : FSP F K)).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have hcl : ((C θ + X) * term).natDegree < n :=
      ((natDegree_mul_le _ _).trans (Nat.add_le_add hcd htl)).trans_lt (by omega)
    have hq' : (q - (term * ψ.atT - (C θ + X) * term)).natDegree ≤ n - 1 :=
      natDegree_le_iff.mpr fun j _ ↦ by
        rw [coeff_sub, coeff_sub]; by_cases hjn : j = n
        · subst j; have htop : coeff (term * ψ.atT) n = coeff q n := by
            rw [← hk, ψ.rank_def, coeff_mul_add_eq_of_natDegree_le htl le_rfl]
            simp only [term, coeff_monomial, ↓reduceIte, ← frobPow_eq_iterate]
            rw [← leadingCoeff_def, ← ψ.leadCoeff_def, ← ψ.rank_def, hk, ← hq_eq,
              leadingCoeff_def, div_mul_cancel₀ _ hfp]
          rw [htop, coeff_eq_zero_of_natDegree_lt hcl, sub_zero, sub_self]
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j),
            coeff_eq_zero_of_natDegree_lt (by omega : (term * ψ.atT).natDegree < j),
            coeff_eq_zero_of_natDegree_lt (by omega : ((C θ + X) * term).natDegree < j)]
    obtain ⟨u', r, hqr, hr'⟩ := ih (n - 1) (Nat.sub_lt (by omega) Nat.one_pos) _ hq'
    exact ⟨term + u', r, by rw [add_mul, mul_add,
      ← add_sub_cancel (term * ψ.atT - (C θ + X) * term) q, hqr]; abel, hr'⟩

/-- Unique quotient `u` in `p = (u * ψ.atT - (C θ + X) * u) + r` with `r.natDegree < ψ.rank`. -/
def quotModDrinfeld {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    (p : FrobeniusSkewPoly F K) : FrobeniusSkewPoly F K := (exists_reduce ψ hr p).choose
/-- Unique remainder `r` in `p = (u * ψ.atT - (C θ + X) * u) + r` with `r.natDegree < ψ.rank`. -/
def remModDrinfeld {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    (p : FrobeniusSkewPoly F K) : FrobeniusSkewPoly F K := (exists_reduce ψ hr p).choose_spec.choose

section ReduceProps
variable {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
/-- Decomposition identity for right-reduction modulo a Drinfeld module of rank $\ge 2$. -/
theorem quotModDrinfeld_add_remModDrinfeld (p : FrobeniusSkewPoly F K) :
    (quotModDrinfeld ψ hr p * ψ.atT - (C θ + X) * quotModDrinfeld ψ hr p) +
      remModDrinfeld ψ hr p = p := (exists_reduce ψ hr p).choose_spec.choose_spec.1.symm
/-- Degree bound `(remModDrinfeld ψ hr p).natDegree < ψ.rank`. -/
theorem remModDrinfeld_natDegree_lt (p : FrobeniusSkewPoly F K) :
    (remModDrinfeld ψ hr p).natDegree < ψ.rank := (exists_reduce ψ hr p).choose_spec.choose_spec.2
/-- Uniqueness characterization of `quotModDrinfeld` and `remModDrinfeld`. -/
theorem eq_quotModDrinfeld_and_remModDrinfeld {p : FrobeniusSkewPoly F K}
    (u r : FrobeniusSkewPoly F K) (hdeg : r.natDegree < ψ.rank)
    (hp : p = (u * ψ.atT - (C θ + X) * u) + r) :
    u = quotModDrinfeld ψ hr p ∧ r = remModDrinfeld ψ hr p :=
  reduce_uniq ψ hr hdeg (remModDrinfeld_natDegree_lt ψ hr p) hp
    (quotModDrinfeld_add_remModDrinfeld ψ hr p).symm
private lemma qr_add (p q : FSP F K) :
    quotModDrinfeld ψ hr (p + q) = quotModDrinfeld ψ hr p + quotModDrinfeld ψ hr q ∧
      remModDrinfeld ψ hr (p + q) = remModDrinfeld ψ hr p + remModDrinfeld ψ hr q :=
  have h := eq_quotModDrinfeld_and_remModDrinfeld ψ hr (p := p + q) (quotModDrinfeld ψ hr p +
    quotModDrinfeld ψ hr q) (remModDrinfeld ψ hr p + remModDrinfeld ψ hr q)
    ((natDegree_add_le _ _).trans_lt (max_lt (remModDrinfeld_natDegree_lt ψ hr p)
      (remModDrinfeld_natDegree_lt ψ hr q))) (by
    conv_lhs =>
      rw [← quotModDrinfeld_add_remModDrinfeld ψ hr p, ← quotModDrinfeld_add_remModDrinfeld ψ hr q]
    simp only [add_mul, mul_add]; abel)
  ⟨h.1.symm, h.2.symm⟩
private lemma qr_smul (c : F) (p : FSP F K) :
    quotModDrinfeld ψ hr (c • p) = c • quotModDrinfeld ψ hr p ∧
      remModDrinfeld ψ hr (c • p) = c • remModDrinfeld ψ hr p :=
  have h := eq_quotModDrinfeld_and_remModDrinfeld ψ hr (p := c • p) (c • quotModDrinfeld ψ hr p)
    (c • remModDrinfeld ψ hr p) ((natDegree_le_iff.mpr fun _ hn ↦ by
      rw [coeff_smul, coeff_eq_zero_of_natDegree_lt hn, smul_zero]).trans_lt
      (remModDrinfeld_natDegree_lt ψ hr p)) (by
    conv_lhs => rw [← quotModDrinfeld_add_remModDrinfeld ψ hr p]
    rw [smul_add, smul_sub, smul_mul_assoc, mul_smul_comm])
  ⟨h.1.symm, h.2.symm⟩
@[simp] theorem remModDrinfeld_zero : remModDrinfeld ψ hr 0 = 0 := by
  simpa using (qr_smul ψ hr 0 0).2
@[simp] theorem quotModDrinfeld_zero : quotModDrinfeld ψ hr 0 = 0 := by
  simpa using (qr_smul ψ hr 0 0).1
@[simp] theorem remModDrinfeld_add (p q : FrobeniusSkewPoly F K) :
    remModDrinfeld ψ hr (p + q) = remModDrinfeld ψ hr p + remModDrinfeld ψ hr q :=
  (qr_add ψ hr p q).2
@[simp] theorem quotModDrinfeld_add (p q : FrobeniusSkewPoly F K) :
    quotModDrinfeld ψ hr (p + q) = quotModDrinfeld ψ hr p + quotModDrinfeld ψ hr q :=
  (qr_add ψ hr p q).1
@[simp] theorem remModDrinfeld_neg (p : FrobeniusSkewPoly F K) :
    remModDrinfeld ψ hr (-p) = -remModDrinfeld ψ hr p := by simpa using (qr_smul ψ hr (-1) p).2
@[simp] theorem quotModDrinfeld_neg (p : FrobeniusSkewPoly F K) :
    quotModDrinfeld ψ hr (-p) = -quotModDrinfeld ψ hr p := by simpa using (qr_smul ψ hr (-1) p).1
@[simp] theorem remModDrinfeld_sub (p q : FrobeniusSkewPoly F K) :
    remModDrinfeld ψ hr (p - q) = remModDrinfeld ψ hr p - remModDrinfeld ψ hr q := by
  simp [sub_eq_add_neg]
@[simp] theorem quotModDrinfeld_sub (p q : FrobeniusSkewPoly F K) :
    quotModDrinfeld ψ hr (p - q) = quotModDrinfeld ψ hr p - quotModDrinfeld ψ hr q := by
  simp [sub_eq_add_neg]
@[simp] theorem remModDrinfeld_smul (c : F) (p : FrobeniusSkewPoly F K) :
    remModDrinfeld ψ hr (c • p) = c • remModDrinfeld ψ hr p := (qr_smul ψ hr c p).2
@[simp] theorem quotModDrinfeld_smul (c : F) (p : FrobeniusSkewPoly F K) :
    quotModDrinfeld ψ hr (c • p) = c • quotModDrinfeld ψ hr p := (qr_smul ψ hr c p).1
/-- A skew polynomial of $\tau$-degree strictly below $\mathrm{rk}\,\psi$ is its own remainder. -/
theorem remModDrinfeld_eq_self {p : FrobeniusSkewPoly F K} (hp : p.natDegree < ψ.rank) :
    remModDrinfeld ψ hr p = p :=
  (eq_quotModDrinfeld_and_remModDrinfeld ψ hr 0 p hp (by simp)).2.symm
/-- An inner biderivation $u\psi_t - (\theta + \tau) u$ reduces to zero remainder. -/
theorem remModDrinfeld_inner (u : FrobeniusSkewPoly F K) :
    remModDrinfeld ψ hr (u * ψ.atT - (C θ + X) * u) = 0 :=
  (eq_quotModDrinfeld_and_remModDrinfeld ψ hr u 0 (by simp [ψ.rank_pos]) (by simp)).2.symm
/-- Right-reduction preserves the constant-term differential $\partial$. -/
theorem diffConstAlgHom_remModDrinfeld (p : FrobeniusSkewPoly F K) :
    diffConstAlgHom F K (remModDrinfeld ψ hr p) = diffConstAlgHom F K p := by
  have h1 := congrArg (diffConstAlgHom F K) (quotModDrinfeld_add_remModDrinfeld ψ hr p)
  have h0 : diffConstAlgHom F K (quotModDrinfeld ψ hr p * ψ.atT -
      (C θ + X) * quotModDrinfeld ψ hr p) = 0 := by simp [ψ.diffConst_eq, mul_comm]
  rw [map_add, h0, zero_add] at h1; exact h1
/-- Base-change compatibility of `remModDrinfeld` along any field extension `f : K →ₐ[F] L`. -/
theorem remModDrinfeld_baseChange {L : Type w} [Field L] [Algebra F L] (f : K →ₐ[F] L)
    (hpos : 0 < (baseChangeAlgHom F K f ψ.atT).natDegree)
    (hr' : 2 ≤ (ψ.baseChange f hpos).rank) (p : FrobeniusSkewPoly F K) :
    baseChangeAlgHom F K f (remModDrinfeld ψ hr p) =
      remModDrinfeld (ψ.baseChange f hpos) hr' (baseChangeAlgHom F K f p) :=
  (eq_quotModDrinfeld_and_remModDrinfeld (ψ.baseChange f hpos) hr' (p := baseChangeAlgHom F K f p)
    (baseChangeAlgHom F K f (quotModDrinfeld ψ hr p))
    (baseChangeAlgHom F K f (remModDrinfeld ψ hr p))
    (by rw [(bc_rank_lc ψ f hpos).1, natDegree_baseChangeAlgHom]
        exact remModDrinfeld_natDegree_lt ψ hr p)
    (by conv_lhs => rw [← quotModDrinfeld_add_remModDrinfeld ψ hr p]
        simp [DrinfeldModule.baseChange_atT])).2
end ReduceProps

section BCHelpers
variable (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
private abbrev bcDr {θ : K} (ψ : DrinfeldModule F K θ) :
    DrinfeldModule F L ((Algebra.algHom F K L) θ) :=
  ψ.baseChange (Algebra.algHom F K L) (by rw [natDegree_baseChangeAlgHom]; exact ψ.pos_rank)
private lemma bcDr_rank {θ : K} (ψ : DrinfeldModule F K θ) : (bcDr L ψ).rank = ψ.rank :=
  (bc_rank_lc ψ (Algebra.algHom F K L) _).1
private lemma bcDr_atT {θ : K} (ψ : DrinfeldModule F K θ) : bcPoly F K L ψ.atT = (bcDr L ψ).atT :=
  (DrinfeldModule.baseChange_atT (Algebra.algHom F K L) ψ _).symm
private abbrev remBC {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank) : FSP F L → FSP F L :=
  remModDrinfeld (bcDr L ψ) ((bcDr_rank L ψ).symm ▸ hr)
private abbrev quotBC {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank) : FSP F L → FSP F L :=
  quotModDrinfeld (bcDr L ψ) ((bcDr_rank L ψ).symm ▸ hr)
private lemma remBC_eq_self {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank) {p : FSP F L}
    (hp : p.natDegree < (bcDr L ψ).rank) : remBC L ψ hr p = p := remModDrinfeld_eq_self _ _ hp
private lemma quotBC_add_remBC {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank) (p : FSP F L) :
    remBC L ψ hr p = p - (quotBC L ψ hr p * (bcDr L ψ).atT -
      (C ((Algebra.algHom F K L) θ) + X) * quotBC L ψ hr p) :=
  eq_sub_of_add_eq' (quotModDrinfeld_add_remModDrinfeld (bcDr L ψ) _ p)
end BCHelpers
private lemma derIn_atX {θ : K} {d e : ℕ} {Φ : TModule F K θ d} {Ψ : TModule F K θ e}
    {δ : derZeroSubmodule Φ Ψ} (hδ : δ ∈ derZeroInSubmodule Φ Ψ) :
    ∃ U : Matrix (Fin e) (Fin d) (FSP F K), δ.1 Polynomial.X = U * Φ.atT - Ψ.atT * U :=
  mem_derInSubmodule_iff_atX.mp <| by
    simpa using ExtZeroOne.mk_eq_mk_iff.mp
      (((Submodule.Quotient.mk_eq_zero (derZeroInSubmodule Φ Ψ)).mpr hδ).trans
        ExtZeroOne.mk_zero.symm)
private lemma extZ_mk_eq_atX {θ : K} {d : ℕ} {Φ : TModule F K θ d} (L : Type v) [Field L]
    [Algebra F L] [Algebra K L] [IsScalarTower F K L] {δ₁ δ₂ : DerZ Φ L}
    (h : δ₁.1 Polynomial.X = δ₂.1 Polynomial.X) : ExtZeroOne.mk δ₁ = ExtZeroOne.mk δ₂ :=
  congrArg ExtZeroOne.mk (Subtype.ext (Biderivation.ext_atX h))
private lemma pfv_lt_bc {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank) (L : Type w)
    [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] (v : Fin (ψ.rank - 1) → L) :
    (pfv F L (ψ.rank - 1) v).natDegree < (bcDr L ψ).rank := by
  rw [bcDr_rank]; exact (natDegree_pfv_lt _).trans_le (by omega)
private lemma pfv_remBC {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank) (L : Type w)
    [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] {p : FSP F L}
    (hp0 : diffConstAlgHom F L p = 0) :
    pfv F L (ψ.rank - 1) (fun i ↦ (remBC L ψ hr p).coeff (i.1 + 1)) = remBC L ψ hr p := by
  have hlt : (remBC L ψ hr p).natDegree < ψ.rank := by
    rw [← bcDr_rank L ψ]; exact remModDrinfeld_natDegree_lt _ _ _
  refine fsp_ext fun n ↦ ?_; rw [coeff_pfv]; split_ifs with hn
  · simp [Nat.sub_add_cancel hn.1]
  · rcases eq_or_ne n 0 with rfl | _
    · rw [← diffConstAlgHom_eq_coeff_zero, diffConstAlgHom_remModDrinfeld, hp0]
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
private lemma bc_pfv {L₁ L₂ : Type w} [Field L₁] [Algebra F L₁] [Algebra K L₁]
    [IsScalarTower F K L₁] [Field L₂] [Algebra F L₂] [Algebra K L₂] [IsScalarTower F K L₂]
    (g : L₁ →ₐ[K] L₂) {m : ℕ} (v : Fin m → L₁) :
    baseChangeAlgHom F L₁ (g.restrictScalars F) (pfv F L₁ m v) = pfv F L₂ m (g ∘ v) := by
  change baseChangeAlgHom F L₁ (g.restrictScalars F) (∑ i : Fin m, C (v i) * X ^ (i.1 + 1)) = _
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_mul, map_pow, baseChangeAlgHom_C, baseChangeAlgHom_X, AlgHom.restrictScalars_apply]; rfl
private lemma equivariant_of_X {θ : K} {d m : ℕ} {Φ : TModule F K θ d} {M : TModule F K θ m}
    (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (e : (Fin m → L) →ₗ[F] ExtZ Φ L)
    (heX : ∀ v, e (M.pointAction L Polynomial.X v) = (Polynomial.X : Polynomial F) • e v)
    (a : Polynomial F) (v : Fin m → L) : e (M.pointAction L a v) = a • e v := by
  have hC (c : F) (y : ExtZ Φ L) : (Polynomial.C c : Polynomial F) • y = c • y := by
    refine ExtZeroOne.induction_on y fun δ ↦ ?_; rw [ExtZeroOne.smul_mk, ← ExtZeroOne.mk_smul]
    exact extZ_mk_eq_atX L (by simp [Biderivation.smulPoly_apply, TModule.eval_C, Matrix.smul_mul])
  induction a using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq, add_smul]
  | monomial n _ =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, hC, ← Polynomial.smul_eq_C_mul,
      map_smul, LinearMap.smul_apply, map_smul]; congr 1
    induction n with | zero => simp | succ _ ihk =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, mul_smul, heX, ihk]

end DrinfeldReduce

/-! ### 2. Duality Representation for Drinfeld Modules -/

section DrinfeldDual
variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

section DrinfeldHelpers
variable (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
private lemma dd_actX_sub {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank)
    (v : Fin (ψ.rank - 1) → L) : let f := Algebra.algHom F K L
    let u : FSP F L := C ((v ⟨ψ.rank - 2, by omega⟩) ^ Nat.card F / f ψ.leadCoeff)
    pfv F L (ψ.rank - 1) ((dualDrinfeld ψ).pointAction L Polynomial.X v) -
        (C (f θ) + X) * pfv F L (ψ.rank - 1) v = (-u) * (bcDr L ψ).atT - (C (f θ) + X) * (-u) := by
  intro f u; let last : Fin (ψ.rank - 1) := ⟨ψ.rank - 2, by omega⟩
  let c := v last; let μ := c ^ Nat.card F / f ψ.leadCoeff
  have haR : f ψ.leadCoeff ≠ 0 := (map_ne_zero_iff (f : K →+* L) f.toRingHom.injective).mpr
    (DrinfeldModule.leadCoeff_ne_zero F K ψ)
  have hact (i : Fin (ψ.rank - 1)) : (dualDrinfeld ψ).pointAction L Polynomial.X v i =
      f θ * v i + (if h : 0 < i.1 then (v ⟨i.1 - 1, by omega⟩) ^ Nat.card F else 0) -
        f (ψ.atT.coeff (i.1 + 1) / ψ.leadCoeff) * c ^ Nat.card F +
        (if i.1 = 0 then f ((frobPow F K 1 ψ.leadCoeff)⁻¹) * (c ^ Nat.card F) ^ Nat.card F
          else 0) := by
    simp only [TModule.pointAction_X, TModule.matrixApply_apply, dualDrinfeld_atT]
    have hsplit (m : Fin (ψ.rank - 1)) : evalLinearHom F K L (dualDrinfeldMatrix ψ i m) (v m) =
        (if i = m then f θ * v m else 0) + (if i.1 = m.1 + 1 then (v m) ^ Nat.card F else 0) +
        (if m = last then -f (ψ.atT.coeff (i.1 + 1) / ψ.leadCoeff) * c ^ Nat.card F +
          (if i.1 = 0 then f ((frobPow F K 1 ψ.leadCoeff)⁻¹) * (c ^ Nat.card F) ^ Nat.card F
            else 0) else 0) := by
      rw [dualDrinfeldMatrix_apply]; by_cases hm : m.1 + 1 < ψ.rank - 1
      · simp only [hm, ↓reduceIte, show m ≠ last from fun h ↦ by subst h; dsimp [last] at hm; omega,
          map_add, LinearMap.add_apply, eval_ite, evalLinearHom_C, evalLinearHom_X, ← algHom_eq,
          Fin.ext_iff, add_zero, f]
      · obtain rfl : m = last := Fin.ext (by have := m.isLt; dsimp [last]; omega)
        have hne : i.1 ≠ last.1 + 1 := by have := i.isLt; dsimp [last]; omega
        simp only [hm, ↓reduceIte, hne,
          show i.1 = ψ.rank - 2 ↔ i = last from by simp [Fin.ext_iff, last], add_zero, map_add,
          map_sub, LinearMap.add_apply, LinearMap.sub_apply, eval_C_mul, evalLinearHom_X, c, f]
        by_cases h1 : i = last <;> by_cases h0 : i.1 = 0 <;>
          · simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte, pow_two, map_mul,
              mul_apply_eq_comp, evalLinearHom_C, evalLinearHom_X, ← algHom_eq, map_zero,
              LinearMap.zero_apply]; ring
    have hS2 : (∑ m : Fin (ψ.rank - 1), if i.1 = m.1 + 1 then (v m) ^ Nat.card F else 0) =
        if h : 0 < i.1 then (v ⟨i.1 - 1, by omega⟩) ^ Nat.card F else 0 := by
      split_ifs with hi
      · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩ (fun _ _ hm ↦ by
          split_ifs <;> [exact absurd (Fin.ext (by dsimp; omega)) hm; rfl])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [Nat.sub_add_cancel hi]
      · exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> first | omega | rfl
    rw [Finset.sum_congr rfl fun m _ ↦ hsplit m, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', hS2]; simp only [Finset.mem_univ, ↓reduceIte]; ring
  refine fsp_ext fun n ↦ ?_
  have hr1 : ((-u) * (bcDr L ψ).atT).coeff n = -(μ * f (ψ.atT.coeff n)) := by
    rw [show (-u : FSP F L) = C (-μ) from by simp [u, μ, c, last], coeff_C_mul,
      DrinfeldModule.baseChange_atT, coeff_baseChangeAlgHom, neg_mul]
  have hr2 : ((C (f θ) + X) * (-u)).coeff n =
      -(if n = 0 then f θ * μ else 0) - (if n = 1 then μ ^ Nat.card F else 0) := by
    rw [mul_neg, coeff_neg, show u = C μ from by simp [u, μ, c, last], add_mul, ← C_mul,
      tau_mul_C, frobPow_one, coeff_add, coeff_C, ← pow_one (X : FSP F L),
      C_mul_X_pow_eq_monomial, coeff_monomial]; split_ifs <;> first | omega | ring
  rw [coeff_sub, coeff_sub, hr1, hr2, add_mul, coeff_add, coeff_C_mul, ← pow_one (X : FSP F L),
    coeff_X_pow_mul]; simp_rw [coeff_pfv]
  by_cases hn0 : n = 0
  · subst hn0; simp [ψ.diffConst_eq ▸ (diffConstAlgHom_eq_coeff_zero F K ψ.atT).symm, mul_comm]
  · by_cases hnlt : n < ψ.rank
    · have hact' := hact ⟨n - 1, by omega⟩
      simp only [show n - 1 < ψ.rank - 1 by omega, Nat.pos_of_ne_zero hn0, and_self, ↓reduceDIte]
      by_cases hn1 : n = 1
      · subst hn1; simp only [Nat.sub_self, lt_self_iff_false, ↓reduceDIte, hact', ↓reduceIte,
          false_and, map_zero, map_div₀, map_inv₀, frobPow_one, map_pow]
        dsimp [μ, f]; rw [div_pow]; field_simp; ring
      · simp only [show 1 ≤ n by omega, ↓reduceIte, show 0 < n - 1 ∧ n - 1 - 1 < ψ.rank - 1 by
          omega, ↓reduceDIte, hact', show n - 1 ≠ 0 by omega, hn0, hn1,
          show n - 1 + 1 = n by omega, frobPow_one, map_div₀]; dsimp [μ]; field_simp; ring
    · by_cases hneq : n = ψ.rank
      · subst hneq; have hlc : ψ.atT.coeff ψ.rank = ψ.leadCoeff := by
          rw [ψ.leadCoeff_def, leadingCoeff_def, ψ.rank_def]
        simp only [show ¬(0 < ψ.rank ∧ ψ.rank - 1 < ψ.rank - 1) by omega, ↓reduceDIte,
          show 1 ≤ ψ.rank by omega, ↓reduceIte, show 0 < ψ.rank - 1 ∧ ψ.rank - 1 - 1 < ψ.rank - 1
          by omega, show (⟨ψ.rank - 1 - 1, by omega⟩ : Fin (ψ.rank - 1)) = last from
          Fin.ext (by dsimp [last]; omega), hlc, show ψ.rank ≠ 0 by omega,
          show ψ.rank ≠ 1 by omega, frobPow_one]; dsimp [μ, c]; rw [div_mul_cancel₀ _ haR]; ring
      · have hq0 : ψ.atT.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by rw [← ψ.rank_def]; omega)
        simp only [show ¬(0 < n ∧ n - 1 < ψ.rank - 1) by omega, ↓reduceDIte, show ¬(0 < n - 1 ∧
          n - 1 - 1 < ψ.rank - 1) by omega, hq0, hn0, show n ≠ 1 by omega, ↓reduceIte, map_zero,
          mul_zero, sub_zero, zero_sub, neg_zero]; split_ifs <;> simp
private def ddDer0 {θ : K} (ψ : DrinfeldModule F K θ) :
    (Fin (ψ.rank - 1) → L) →ₗ[F] DerZ ψ.toTModule L where
  toFun v := ⟨Biderivation.ofMatrix (Matrix.of fun _ _ ↦ pfv F L (ψ.rank - 1) v),
    by rw [mem_derZeroSubmodule_iff, Biderivation.ofMatrix_X]; ext; simp [diffConst_pfv]⟩
  map_add' _ _ := Subtype.ext (Biderivation.ext_atX (by ext; simp))
  map_smul' _ _ := Subtype.ext (Biderivation.ext_atX (by ext; simp))
private def ddFwd {θ : K} (ψ : DrinfeldModule F K θ) :
    (Fin (ψ.rank - 1) → L) →ₗ[F] ExtZ ψ.toTModule L :=
  (derZeroInSubmodule _ _).mkQ.comp (ddDer0 L ψ)
private def ddBwd {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank) :
    ExtZ ψ.toTModule L →ₗ[F] (Fin (ψ.rank - 1) → L) :=
  Submodule.liftQ (derZeroInSubmodule _ _)
    ({ toFun := fun δ m ↦ (remBC L ψ hr (δ.1 Polynomial.X 0 0)).coeff (m.1 + 1)
       map_add' := fun _ _ ↦ by ext; simp
       map_smul' := fun _ _ ↦ by ext; simp } : DerZ ψ.toTModule L →ₗ[F] (Fin (ψ.rank - 1) → L))
    (fun δ hδ ↦ by
      obtain ⟨U, hU⟩ := derIn_atX hδ
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) (FSP F L) ↦ M 0 0) hU
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue,
        TModule.baseChange_atT, Matrix.map_apply, DrinfeldModule.toTModule_atT, Matrix.of_apply,
        carlitzTModule_atT, bcDr_atT] at h00
      have hrem : remBC L ψ hr (δ.1 Polynomial.X 0 0) = 0 :=
        h00 ▸ remModDrinfeld_inner (bcDr L ψ) _ (U 0 0)
      ext m; simp [hrem])
private lemma dd_mem_derIn {θ : K} (ψ : DrinfeldModule F K θ) (w : Fin (ψ.rank - 1) → L)
    (δ : DerZ ψ.toTModule L) (u : FSP F L)
    (h : pfv F L (ψ.rank - 1) w - δ.1 Polynomial.X 0 0 =
      u * (bcDr L ψ).atT - (C ((Algebra.algHom F K L) θ) + X) * u) :
    ExtZeroOne.mk (ddDer0 L ψ w) = ExtZeroOne.mk δ := by
  rw [ExtZeroOne.mk_eq_mk_iff, mem_derInSubmodule_iff_atX]
  refine ⟨Matrix.of fun _ _ ↦ u, Matrix.ext fun i j ↦ ?_⟩; fin_cases i; fin_cases j
  simp only [ddDer0, LinearMap.coe_mk, AddHom.coe_mk, Biderivation.coe_sub, Pi.sub_apply,
    Matrix.sub_apply, Biderivation.ofMatrix_X, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one,
    TModule.baseChange_atT, Matrix.map_apply, DrinfeldModule.toTModule_atT, carlitzTModule_atT,
    bcDr_atT]; exact h
end DrinfeldHelpers

/-- The explicit $t$-module `dualDrinfeld ψ` represents the dual
$\mathrm{Ext}^1_{0,\tau}(\psi, C)$ for every Drinfeld module $\psi$ of rank $\ge 2$
(`[GKK, KK25]`, `DDC.tex:466-524`). -/
theorem dualDrinfeld_representsDual {θ : K} (ψ : DrinfeldModule F K θ) (hr : 2 ≤ ψ.rank) :
    RepresentsDual ψ.toTModule (dualDrinfeld ψ) := by
  let eEquiv (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] :
      (Fin (ψ.rank - 1) → L) ≃+ ExtZ ψ.toTModule L :=
    { toFun := ddFwd L ψ, invFun := ddBwd L ψ hr
      left_inv := fun v ↦ by
        ext m; change (remBC L ψ hr ((ddDer0 L ψ v).1 Polynomial.X 0 0)).coeff _ = v m
        simp [ddDer0, remBC_eq_self L ψ hr (pfv_lt_bc ψ hr L v), coeff_pfv]
      right_inv := fun y ↦ ExtZeroOne.induction_on y fun δ ↦ by
        let r := remBC L ψ hr (δ.1 Polynomial.X 0 0); let u := quotBC L ψ hr (δ.1 Polynomial.X 0 0)
        have hdiff0 : diffConstAlgHom F L (δ.1 Polynomial.X 0 0) = 0 := by
          simpa using congrArg (fun M : Matrix (Fin 1) (Fin 1) L ↦ M 0 0)
            (mem_derZeroSubmodule_iff.mp δ.2)
        change ExtZeroOne.mk (ddDer0 L ψ (fun m ↦ r.coeff (m.1 + 1))) = ExtZeroOne.mk δ
        refine dd_mem_derIn L ψ _ δ (-u) ?_
        rw [pfv_remBC ψ hr L hdiff0, quotBC_add_remBC L ψ hr (δ.1 Polynomial.X 0 0), neg_mul,
          mul_neg]; dsimp [u]; abel
      map_add' := (ddFwd L ψ).map_add }
  rw [representsDual_iff]
  refine ⟨fun L _ _ _ _ ↦ eEquiv L, fun L _ _ _ _ a v ↦ ?_, fun L₁ L₂ _ _ _ _ _ _ _ _ g v ↦ ?_⟩
  · refine equivariant_of_X L (ddFwd L ψ) (fun w ↦ ?_) a v
    change ExtZeroOne.mk (ddDer0 L ψ _) = Polynomial.X • ExtZeroOne.mk (ddDer0 L ψ w)
    rw [ExtZeroOne.smul_mk]; refine dd_mem_derIn L ψ _ _
      (-C ((w ⟨ψ.rank - 2, by omega⟩) ^ Nat.card F / (Algebra.algHom F K L) ψ.leadCoeff)) ?_
    simp only [ddDer0, LinearMap.coe_mk, AddHom.coe_mk, Biderivation.smulPoly_apply,
      TModule.eval_X, carlitzTModule_atT, DrinfeldModule.toTModule_atT, Matrix.mul_apply,
      Fin.sum_univ_one, Biderivation.ofMatrix_X, Matrix.of_apply]
    exact dd_actX_sub L ψ hr w
  · change ExtZeroOne.mk (ddDer0 L₂ ψ (g ∘ v)) =
      ExtZeroOne.mapFieldHom ψ.toTModule g (ExtZeroOne.mk (ddDer0 L₁ ψ v))
    rw [ExtZeroOne.mapFieldHom_mk]; exact extZ_mk_eq_atX L₂ (Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j; simp [ddDer0, bc_pfv])

end DrinfeldDual


/-! ### 3. Dual Triangular Biderivation (`dualBideriv`) and $t$-Module (`dualTriangular`) -/

section DualTriangularSection
variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private def diSeq {θ : K} (ψ₁ : DrinfeldModule F K θ) : FSP F K →ₗ[F] (ℕ → FSP F K) where
  toFun δ n := C (-(δ.coeff n / ψ₁.leadCoeff)) * X
  map_add' _ _ := funext fun _ ↦ by rw [coeff_add, add_div, neg_add, map_add, add_mul]; rfl
  map_smul' c δ := funext fun n ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply]
    change C (-((c • δ).coeff n / ψ₁.leadCoeff)) * X = c • (C (-(δ.coeff n / ψ₁.leadCoeff)) * X)
    rw [← pow_one (X : FSP F K), C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial,
      smul_monomial, coeff_smul, smul_div_assoc, smul_neg]
private lemma diffConst_diSeq {θ : K} (ψ₁ : DrinfeldModule F K θ) (δ : FSP F K) (n : ℕ) :
    diffConstAlgHom F K (diSeq ψ₁ δ n) = 0 := by simp [diSeq]
private lemma diSeq_eq_zero {θ : K} (ψ₁ : DrinfeldModule F K θ) (δ : FSP F K) {n : ℕ}
    (hn : δ.natDegree < n) : diSeq ψ₁ δ n = 0 := by simp [diSeq, coeff_eq_zero_of_natDegree_lt hn]
private def drStep {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : ℕ) :
    (ℕ → FSP F K) →ₗ[F] (ℕ → FSP F K) where
  toFun P n := let k := d - ψ₂.rank; let M := C ((frobPow F K k ψ₂.leadCoeff)⁻¹) * P d
    P n - (if k ≤ n ∧ n - k ≤ ψ₂.rank then C (frobPow F K k (ψ₂.atT.coeff (n - k))) * M else 0)
      + (if n = k then C θ * M else 0) + (if n = k + 1 then X * M else 0)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add]; split_ifs <;> abel
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, mul_smul_comm, smul_add, smul_sub, RingHom.id_apply]
    split_ifs <;> simp
private def drLoop {θ : K} (ψ₂ : DrinfeldModule F K θ) : ℕ → ((ℕ → FSP F K) →ₗ[F] (ℕ → FSP F K))
  | 0 => LinearMap.id
  | d + 1 => if ψ₂.rank ≤ d + 1 then (drLoop ψ₂ d).comp (drStep ψ₂ (d + 1)) else LinearMap.id
private lemma drLoop_of_lt {θ : K} (ψ₂ : DrinfeldModule F K θ) {d : ℕ} (hd : d < ψ₂.rank)
    (P : ℕ → FSP F K) : drLoop ψ₂ d P = P := by
  cases d with | zero => rfl | succ d => simp [drLoop, show ¬ (ψ₂.rank ≤ d + 1) by omega]
private lemma drLoop_eq_of_le {θ : K} (ψ₂ : DrinfeldModule F K θ) {d₀ N : ℕ} (hle : d₀ ≤ N)
    {P : ℕ → FSP F K} (hP : ∀ m, d₀ < m → P m = 0) : drLoop ψ₂ N P = drLoop ψ₂ d₀ P := by
  induction N with
  | zero => rw [Nat.eq_zero_of_le_zero hle]
  | succ d ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt; · rfl
    dsimp [drLoop]; split_ifs
    · rw [LinearMap.comp_apply, show drStep ψ₂ (d + 1) P = P from
        funext fun _ ↦ by simp [drStep, hP (d + 1) hlt]]; exact ih (Nat.lt_succ_iff.mp hlt)
    · exact (drLoop_of_lt ψ₂ (by omega) P).symm
private lemma diffConst_drLoop {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : ℕ) {P : ℕ → FSP F K}
    (hP : ∀ m, diffConstAlgHom F K (P m) = 0) (n : ℕ) :
    diffConstAlgHom F K (drLoop ψ₂ d P n) = 0 := by
  induction d generalizing P with
  | zero => exact hP n
  | succ d ih =>
    dsimp [drLoop]; split_ifs <;> [refine ih fun m ↦ ?_; exact hP n]
    dsimp [drStep]; have hM : diffConstAlgHom F K
      (C ((frobPow F K (d + 1 - ψ₂.rank) ψ₂.leadCoeff)⁻¹) * P (d + 1)) = 0 := by simp [hP (d + 1)]
    rw [map_add, map_add, map_sub, hP m]; split_ifs <;> simp [hM]
private lemma drLoop_coeff_zero {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : ℕ) {P : ℕ → FSP F K}
    (hP0 : P 0 = 0) : drLoop ψ₂ d P 0 = 0 := by
  induction d generalizing P with
  | zero => exact hP0
  | succ d ih =>
    dsimp [drLoop]; split_ifs <;> [refine ih ?_; exact hP0]
    dsimp [drStep]; by_cases hk : d + 1 - ψ₂.rank = 0
    · simp [hk, hP0, ← diffConstAlgHom_eq_coeff_zero, ψ₂.diffConst_eq]
    · simp [hk, show (0 : ℕ) ≠ d + 1 - ψ₂.rank by omega, hP0]
private lemma drLoop_eq_zero {θ : K} (ψ₂ : DrinfeldModule F K θ) (hr₂ : 2 ≤ ψ₂.rank) (d : ℕ)
    {P : ℕ → FSP F K} (hP : ∀ m, d < m → P m = 0) {m : ℕ} (hm : ψ₂.rank ≤ m) :
    drLoop ψ₂ d P m = 0 := by
  induction d generalizing P with
  | zero => exact hP m (by omega)
  | succ d ih =>
    dsimp [drLoop]; split_ifs with h <;> [refine ih fun k hk ↦ ?_; exact hP m (by omega)]
    dsimp [drStep]; simp only [show k ≠ d + 1 - ψ₂.rank by omega,
      show k ≠ d + 1 - ψ₂.rank + 1 by omega, ↓reduceIte, add_zero]
    rcases eq_or_lt_of_le (by omega : d + 1 ≤ k) with rfl | hlt
    · have hfp : frobPow F K (d + 1 - ψ₂.rank) ψ₂.leadCoeff ≠ 0 :=
        frobPow_apply F K _ _ ▸ pow_ne_zero _ (DrinfeldModule.leadCoeff_ne_zero F K ψ₂)
      have hlc : ψ₂.atT.coeff ψ₂.rank = ψ₂.leadCoeff := by
        rw [ψ₂.leadCoeff_def, leadingCoeff_def, ψ₂.rank_def]
      simp only [show d + 1 - ψ₂.rank ≤ d + 1 ∧ d + 1 - (d + 1 - ψ₂.rank) ≤ ψ₂.rank by omega,
        and_self, ↓reduceIte]
      rw [show d + 1 - (d + 1 - ψ₂.rank) = ψ₂.rank by omega, hlc, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hfp, C_one, one_mul, sub_self]
    · split_ifs <;> [omega; simp [hP k hlt]]
private lemma drLoop_bc {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : ℕ) (P : ℕ → FSP F K) {L : Type w}
    [Field L] [Algebra F L] (f : K →ₐ[F] L)
    (hpos₂ : 0 < (baseChangeAlgHom F K f ψ₂.atT).natDegree) (n : ℕ) :
    baseChangeAlgHom F K f (drLoop ψ₂ d P n) =
      drLoop (ψ₂.baseChange f hpos₂) d (fun m ↦ baseChangeAlgHom F K f (P m)) n := by
  obtain ⟨hrk, hlc⟩ := bc_rank_lc ψ₂ f hpos₂; induction d generalizing P with
  | zero => rfl
  | succ d ih =>
    dsimp [drLoop]; rw [hrk]; split_ifs <;> [skip; rfl]
    rw [LinearMap.comp_apply, ih]
    exact congrArg (fun p ↦ drLoop (ψ₂.baseChange f hpos₂) d p n) (funext fun m ↦ by
      dsimp [drStep]; rw [hrk, hlc]
      simp only [map_add, map_sub, DrinfeldModule.baseChange_atT, coeff_baseChangeAlgHom]
      split_ifs <;> simp [frobPow_apply, map_pow, map_inv₀])
section InterpHelpers
variable (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
private def ipoly (N : ℕ) (P : ℕ → FSP F K) (c : L) : FSP F L :=
  ∑ n ∈ Finset.range (N + 1), C (evalLinearHom F K L (P n) c) * X ^ n
private lemma coeff_ipoly (N : ℕ) (P : ℕ → FSP F K) (c : L) (n : ℕ) :
    (ipoly (F := F) (K := K) L N P c).coeff n =
      if n ≤ N then evalLinearHom F K L (P n) c else 0 := by
  rw [ipoly, finsetSum_coeff]; simp_rw [C_mul_X_pow_eq_monomial, coeff_monomial]
  rw [Finset.sum_ite_eq']; simp
private lemma ipoly_step {θ : K} (ψ₂ : DrinfeldModule F K θ) (hr₂ : 2 ≤ ψ₂.rank) {d N : ℕ}
    (hd : ψ₂.rank ≤ d) (hdN : d ≤ N) (P : ℕ → FSP F K) (c : L) :
    let f := Algebra.algHom F K L; let k := d - ψ₂.rank
    let μ := evalLinearHom F K L (C ((frobPow F K k ψ₂.leadCoeff)⁻¹) * P d) c; let u := C μ * X ^ k
    ipoly (F := F) (K := K) L N (drStep ψ₂ d P) c =
      ipoly (F := F) (K := K) L N P c - (u * (bcDr L ψ₂).atT - (C (f θ) + X) * u) := by
  intro f k μ u; refine fsp_ext fun n ↦ ?_; rw [coeff_sub, coeff_sub, coeff_ipoly, coeff_ipoly]
  have h1 : (u * (bcDr L ψ₂).atT).coeff n =
      if k ≤ n then μ * frobPow F L k (f (ψ₂.atT.coeff (n - k))) else 0 := by
    dsimp [u]; rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul, DrinfeldModule.baseChange_atT,
      coeff_baseChangeAlgHom]; split_ifs <;> simp [f]
  have h2 : ((C (f θ) + X) * u).coeff n =
      (if n = k then f θ * μ else 0) + (if n = k + 1 then μ ^ Nat.card F else 0) := by
    dsimp [u]; rw [add_mul, ← mul_assoc, ← C_mul, ← mul_assoc (X : FSP F L), tau_mul_C,
      frobPow_one, mul_assoc, ← pow_succ', C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial,
      coeff_add, coeff_monomial, coeff_monomial]
    by_cases h : n = k <;> by_cases h' : n = k + 1 <;> simp [h, h', eq_comm]
  rw [h1, h2]; by_cases hnN : n ≤ N
  · have hev (Q : Prop) [Decidable Q] (p : FSP F K) : evalLinearHom F K L (if Q then p else 0) c =
        if Q then evalLinearHom F K L p c else 0 := by split_ifs <;> simp
    have hM1 (a : K) : evalLinearHom F K L
        (C a * (C (frobPow F K (d - ψ₂.rank) ψ₂.leadCoeff)⁻¹ * P d)) c =
        (Algebra.algHom F K L) a * μ := eval_C_mul L a _ c
    have hM3 : evalLinearHom F K L (X * (C (frobPow F K (d - ψ₂.rank) ψ₂.leadCoeff)⁻¹ * P d)) c =
        μ ^ Nat.card F := by rw [map_mul, mul_apply_eq_comp, evalLinearHom_X]
    dsimp [k, f]; simp only [hnN, ↓reduceIte, drStep, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      map_sub, LinearMap.add_apply, LinearMap.sub_apply, hev, hM1, hM3, algMap_frob]
    by_cases hle : n - (d - ψ₂.rank) ≤ ψ₂.rank
    · by_cases hk : d - ψ₂.rank ≤ n <;> simp only [hk, hle, and_self, false_and, ↓reduceIte] <;>
        split_ifs <;> first | omega | ring
    · have hklt : ψ₂.atT.natDegree < n - (d - ψ₂.rank) := by rw [← ψ₂.rank_def]; omega
      simp [hle, coeff_eq_zero_of_natDegree_lt hklt, show n ≠ d - ψ₂.rank by omega,
        show n ≠ d - ψ₂.rank + 1 by omega]
  · have hlt : ψ₂.atT.natDegree < n - k := by rw [← ψ₂.rank_def]; omega
    simp [hnN, show n ≠ k by omega, show n ≠ k + 1 by omega, coeff_eq_zero_of_natDegree_lt hlt]
private lemma ipoly_loop {θ : K} (ψ₂ : DrinfeldModule F K θ) (hr₂ : 2 ≤ ψ₂.rank) {d N : ℕ}
    (hdN : d ≤ N) (P : ℕ → FSP F K) (c : L) :
    ∃ u : FSP F L, ipoly (F := F) (K := K) L N P c -
        ipoly (F := F) (K := K) L N (drLoop ψ₂ d P) c =
      u * (bcDr L ψ₂).atT - (C ((Algebra.algHom F K L) θ) + X) * u := by
  induction d generalizing P with
  | zero => exact ⟨0, by simp [drLoop]⟩
  | succ d ih =>
    by_cases h : ψ₂.rank ≤ d + 1
    · obtain ⟨u_ih, huh⟩ := ih (by omega) (drStep ψ₂ (d + 1) P)
      refine ⟨C (evalLinearHom F K L (C (frobPow F K (d + 1 - ψ₂.rank) ψ₂.leadCoeff)⁻¹ *
          P (d + 1)) c) * X ^ (d + 1 - ψ₂.rank) + u_ih, ?_⟩
      rw [show drLoop ψ₂ (d + 1) P = drLoop ψ₂ d (drStep ψ₂ (d + 1) P) by simp [drLoop, h],
        ← sub_add_sub_cancel (ipoly (F := F) (K := K) L N P c)
          (ipoly (F := F) (K := K) L N (drStep ψ₂ (d + 1) P) c),
        huh, ipoly_step L ψ₂ hr₂ h hdN P c]; simp only [add_mul, mul_add]; abel
    · exact ⟨0, by simp [drLoop, h]⟩
end InterpHelpers

section DualBiderivProps
variable {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
/-- Dual biderivation block $\delta^\vee \in \mathrm{Mat}_{(r_2 - 1) \times (r_1 - 1)}(K\{\tau\})$
computed by symbolic $c$-parametrized reduction of `-(c^q / a_{r₁}) * δ` modulo $\psi_2$
(`DDC.tex:431-524`). -/
def dualBideriv (δ : FrobeniusSkewPoly F K) :
    Matrix (Fin (ψ₂.rank - 1)) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F K) :=
  let Pred := drLoop ψ₂ δ.natDegree (diSeq ψ₁ δ)
  Matrix.of fun i j ↦ if j.1 + 1 < ψ₁.rank - 1 then 0 else Pred (i.1 + 1)
/-- All entries of `dualBideriv` outside the last column vanish (`[KK25, Cor 8.12]`). -/
theorem dualBideriv_eq_zero_of_ne_last (δ : FrobeniusSkewPoly F K) (i : Fin (ψ₂.rank - 1))
    (j : Fin (ψ₁.rank - 1)) (hj : j.1 + 1 < ψ₁.rank - 1) : dualBideriv ψ₁ ψ₂ δ i j = 0 := by
  simp [dualBideriv, hj]
/-- Every entry of `dualBideriv ψ₁ ψ₂ δ` has vanishing constant-term differential. -/
theorem diffConst_dualBideriv (δ : FrobeniusSkewPoly F K) (i : Fin (ψ₂.rank - 1))
    (j : Fin (ψ₁.rank - 1)) : diffConstAlgHom F K (dualBideriv ψ₁ ψ₂ δ i j) = 0 := by
  dsimp [dualBideriv]; split_ifs <;> [simp; exact diffConst_drLoop _ _ (diffConst_diSeq _ _) _]
/-- The explicit dual triangular $t$-module
$\Upsilon^\vee = \begin{pmatrix} \psi_2^\vee & \delta^\vee \\ 0 & \psi_1^\vee \end{pmatrix}$
(`DDC.tex:399-405, 466-524`). -/
def dualTriangular (δ : FrobeniusSkewPoly F K) :
    TModule F K θ ((ψ₂.rank - 1) + (ψ₁.rank - 1)) :=
  upperBlockDualTModule ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ) (diffConst_dualBideriv ψ₁ ψ₂ δ)
@[simp, grind =]
theorem dualTriangular_atT (δ : FrobeniusSkewPoly F K) : (dualTriangular ψ₁ ψ₂ δ).atT =
    finBlockMatrix (dualDrinfeld ψ₂).atT (dualBideriv ψ₁ ψ₂ δ) 0 (dualDrinfeld ψ₁).atT := by
  simp [dualTriangular]
/-- `dualTriangular` has no nilpotence. -/
theorem dualTriangular_noNilpotence (δ : FrobeniusSkewPoly F K) :
    (dualTriangular ψ₁ ψ₂ δ).NoNilpotence := upperBlockDualTModule_noNilpotence ψ₁ ψ₂ _ _
private lemma dualBideriv_eq_of_le (δ : FSP F K) {N : ℕ} (hN : δ.natDegree ≤ N)
    (i : Fin (ψ₂.rank - 1)) (j : Fin (ψ₁.rank - 1)) : dualBideriv ψ₁ ψ₂ δ i j =
      if j.1 + 1 < ψ₁.rank - 1 then 0 else drLoop ψ₂ N (diSeq ψ₁ δ) (i.1 + 1) := by
  dsimp [dualBideriv]; split_ifs <;> [rfl; rw [drLoop_eq_of_le ψ₂ hN fun _ ↦ diSeq_eq_zero ψ₁ δ]]
@[simp] theorem dualBideriv_add (δ₁ δ₂ : FrobeniusSkewPoly F K) :
    dualBideriv ψ₁ ψ₂ (δ₁ + δ₂) = dualBideriv ψ₁ ψ₂ δ₁ + dualBideriv ψ₁ ψ₂ δ₂ := by
  ext i j; let N := max δ₁.natDegree δ₂.natDegree
  rw [Matrix.add_apply, dualBideriv_eq_of_le ψ₁ ψ₂ (δ₁ + δ₂) (N := N) (natDegree_add_le _ _),
    dualBideriv_eq_of_le ψ₁ ψ₂ δ₁ (N := N) (le_max_left _ _),
    dualBideriv_eq_of_le ψ₁ ψ₂ δ₂ (N := N) (le_max_right _ _)]
  split_ifs <;> simp [map_add]
@[simp] theorem dualBideriv_smul (c : F) (δ : FrobeniusSkewPoly F K) :
    dualBideriv ψ₁ ψ₂ (c • δ) = c • dualBideriv ψ₁ ψ₂ δ := by
  ext i j; rw [Matrix.smul_apply, dualBideriv_eq_of_le ψ₁ ψ₂ (c • δ) (N := δ.natDegree)
    (natDegree_le_iff.mpr fun _ h ↦ by rw [coeff_smul, coeff_eq_zero_of_natDegree_lt h, smul_zero])]
  dsimp [dualBideriv]; split_ifs <;> simp [map_smul]
@[simp] theorem dualBideriv_zero : dualBideriv ψ₁ ψ₂ 0 = 0 := by
  simpa using dualBideriv_smul ψ₁ ψ₂ 0 0
@[simp] theorem dualBideriv_neg (δ : FrobeniusSkewPoly F K) :
    dualBideriv ψ₁ ψ₂ (-δ) = -dualBideriv ψ₁ ψ₂ δ := by
  simpa using dualBideriv_smul ψ₁ ψ₂ (-1) δ
@[simp] theorem dualBideriv_sub (δ₁ δ₂ : FrobeniusSkewPoly F K) :
    dualBideriv ψ₁ ψ₂ (δ₁ - δ₂) = dualBideriv ψ₁ ψ₂ δ₁ - dualBideriv ψ₁ ψ₂ δ₂ := by
  rw [sub_eq_add_neg, dualBideriv_add, dualBideriv_neg, ← sub_eq_add_neg]
theorem dualBideriv_sum {ι : Type*} (s : Finset ι) (f : ι → FrobeniusSkewPoly F K) :
    dualBideriv ψ₁ ψ₂ (∑ x ∈ s, f x) = ∑ x ∈ s, dualBideriv ψ₁ ψ₂ (f x) :=
  map_sum (⟨⟨dualBideriv ψ₁ ψ₂, dualBideriv_zero ψ₁ ψ₂⟩, dualBideriv_add ψ₁ ψ₂⟩ : FSP F K →+ _) f s
/-- Base-change compatibility of `dualBideriv` along any field extension `f : K →ₐ[F] L`. -/
theorem dualBideriv_baseChange (δ : FrobeniusSkewPoly F K) {L : Type w} [Field L] [Algebra F L]
    (f : K →ₐ[F] L) (hpos₁ : 0 < (baseChangeAlgHom F K f ψ₁.atT).natDegree)
    (hpos₂ : 0 < (baseChangeAlgHom F K f ψ₂.atT).natDegree)
    (i : Fin (ψ₂.rank - 1)) (j : Fin (ψ₁.rank - 1)) :
    dualBideriv (ψ₁.baseChange f hpos₁) (ψ₂.baseChange f hpos₂) (baseChangeAlgHom F K f δ)
      (Fin.cast (by rw [(bc_rank_lc ψ₂ f hpos₂).1]) i)
      (Fin.cast (by rw [(bc_rank_lc ψ₁ f hpos₁).1]) j) =
      baseChangeAlgHom F K f (dualBideriv ψ₁ ψ₂ δ i j) := by
  obtain ⟨hrk₁, hlc₁⟩ := bc_rank_lc ψ₁ f hpos₁
  dsimp [dualBideriv]; simp only [hrk₁, natDegree_baseChangeAlgHom]; split_ifs <;> [simp; skip]
  rw [drLoop_bc ψ₂ δ.natDegree (diSeq ψ₁ δ) f hpos₂ (i.1 + 1)]
  exact congrArg (fun p ↦ drLoop (ψ₂.baseChange f hpos₂) δ.natDegree p (i.1 + 1))
    (funext fun _ ↦ by simp [diSeq, hlc₁])
/-- Bridge identity evaluating the last column of `dualBideriv ψ₁ ψ₂ δ` at `c : L` as the
right-reduction modulo `ψ₂_L` of `-(c^q / a_{r₁}) * δ_L`. -/
theorem dualBideriv_eval_spec (δ : FrobeniusSkewPoly F K) (hr₁ : 2 ≤ ψ₁.rank)
    (hr₂ : 2 ≤ ψ₂.rank) (hδ : diffConstAlgHom F K δ = 0)
    (L : Type w) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] (c : L) :
    let f := Algebra.algHom F K L
    let hpos₂ : 0 < (baseChangeAlgHom F K f ψ₂.atT).natDegree := by
      rw [natDegree_baseChangeAlgHom]; exact ψ₂.pos_rank
    let ψ₂L := ψ₂.baseChange f hpos₂
    let hr₂' : 2 ≤ ψ₂L.rank := by rw [(bc_rank_lc ψ₂ f hpos₂).1]; exact hr₂
    ∑ i : Fin (ψ₂.rank - 1),
      C (evalLinearHom F K L (dualBideriv ψ₁ ψ₂ δ i ⟨ψ₁.rank - 2, by omega⟩) c) * X ^ (i.1 + 1) =
      remModDrinfeld ψ₂L hr₂'
        (-(C (c ^ Nat.card F / f ψ₁.leadCoeff) * baseChangeAlgHom F K f δ)) := by
  intro f hpos₂ ψ₂L hr₂'; let N := δ.natDegree; let P₀ := diSeq ψ₁ δ; let Pred := drLoop ψ₂ N P₀
  simp_rw [show ∀ i : Fin (ψ₂.rank - 1), dualBideriv ψ₁ ψ₂ δ i ⟨ψ₁.rank - 2, by omega⟩ =
    Pred (i.1 + 1) from fun _ ↦ by
      dsimp [dualBideriv]
      simp [show ¬(ψ₁.rank - 2 + 1 < ψ₁.rank - 1) by omega, Pred, P₀, N]]
  have hPred0 : Pred 0 = 0 := drLoop_coeff_zero ψ₂ N (by
    simp [P₀, diSeq, ← diffConstAlgHom_eq_coeff_zero, hδ])
  have hPred_rk (m : ℕ) (hm : ψ₂.rank ≤ m) : Pred m = 0 :=
    drLoop_eq_zero ψ₂ hr₂ N (fun _ hk ↦ diSeq_eq_zero ψ₁ δ hk) hm
  have hPred_gt (m : ℕ) (hm : N < m) : Pred m = 0 := by
    by_cases hlt : N < ψ₂.rank
    · rw [show Pred = P₀ from drLoop_of_lt ψ₂ hlt P₀]; exact diSeq_eq_zero ψ₁ δ hm
    · exact hPred_rk m (by omega)
  have hLHS : pfv F L (ψ₂.rank - 1) (fun i ↦ evalLinearHom F K L (Pred (i.1 + 1)) c) =
      ipoly (F := F) (K := K) L N Pred c := by
    refine fsp_ext fun n ↦ ?_; rw [coeff_pfv, coeff_ipoly]
    by_cases h1 : 0 < n ∧ n - 1 < ψ₂.rank - 1 <;> by_cases h2 : n ≤ N
    · simp [h1, h2, show n - 1 + 1 = n by omega]
    · simp [h1, h2, show n - 1 + 1 = n by omega, hPred_gt n (by omega)]
    · rcases eq_or_ne n 0 with rfl | _
      · simp [h2, hPred0]
      · simp [h1, h2, hPred_rk n (by omega)]
    · simp [h1, h2]
  have hP₀ : ipoly (F := F) (K := K) L N P₀ c =
      -(C (c ^ Nat.card F / f ψ₁.leadCoeff) * baseChangeAlgHom F K f δ) := by
    refine fsp_ext fun n ↦ ?_; rw [coeff_ipoly, coeff_neg, coeff_C_mul, coeff_baseChangeAlgHom]
    by_cases hn : n ≤ N
    · simp only [hn, ↓reduceIte, P₀, diSeq, LinearMap.coe_mk, AddHom.coe_mk]
      rw [eval_C_mul, evalLinearHom_X, map_neg, map_div₀]; ring
    · simp [hn, coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hn)]
  obtain ⟨u, hu⟩ := ipoly_loop L ψ₂ hr₂ (le_rfl : N ≤ N) P₀ c
  have hdeg : (pfv F L (ψ₂.rank - 1)
      (fun i ↦ evalLinearHom F K L (Pred (i.1 + 1)) c)).natDegree < ψ₂L.rank := by
    rw [(bc_rank_lc ψ₂ f hpos₂).1]; exact (natDegree_pfv_lt _).trans_le (by omega)
  refine (eq_quotModDrinfeld_and_remModDrinfeld ψ₂L hr₂'
    (p := -(C (c ^ Nat.card F / f ψ₁.leadCoeff) * baseChangeAlgHom F K f δ)) u _ hdeg ?_).2
  rw [hLHS, ← hP₀]; change _ = u * ψ₂L.atT - (C (f θ) + X) * u + _; rw [← hu]; abel
end DualBiderivProps

end DualTriangularSection

/-! ### 4. Duality Representation for Triangular $t$-Modules and Equivalence Invariance -/

section TriangularDualRep
variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]
private abbrev sHd {m₂ m₁ : ℕ} {α : Type*} (v : Fin (m₂ + m₁) → α) : Fin m₂ → α :=
  fun i ↦ v (Fin.castAdd m₁ i)
private abbrev sTl {m₂ m₁ : ℕ} {α : Type*} (v : Fin (m₂ + m₁) → α) : Fin m₁ → α :=
  fun j ↦ v (Fin.natAdd m₂ j)
private lemma sHd_ac {m₂ m₁ : ℕ} {α : Type*} (f₂ : Fin m₂ → α) (f₁ : Fin m₁ → α) :
    sHd (Fin.addCases f₂ f₁) = f₂ := funext fun _ ↦ by simp [sHd]
private lemma sTl_ac {m₂ m₁ : ℕ} {α : Type*} (f₂ : Fin m₂ → α) (f₁ : Fin m₁ → α) :
    sTl (Fin.addCases f₂ f₁) = f₁ := funext fun _ ↦ by simp [sTl]
section TriHelpers
variable (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
private lemma tri_inner {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FSP F K)
    (U : Matrix (Fin 1) (Fin 2) (FSP F L)) :
    let ΥL := (triangularTModule F K ψ₁ ψ₂ δ).baseChange (Algebra.algHom F K L)
    let CL := (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule
    (U * ΥL.atT - CL.atT * U) 0 0 = (U 0 0 * (bcDr L ψ₂).atT + U 0 1 * bcPoly F K L δ) -
      (C ((Algebra.algHom F K L) θ) + X) * U 0 0 ∧ (U * ΥL.atT - CL.atT * U) 0 1 =
      U 0 1 * (bcDr L ψ₁).atT - (C ((Algebra.algHom F K L) θ) + X) * U 0 1 := by
  constructor <;> simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_one, Fin.isValue, TModule.baseChange_atT, Matrix.map_apply, triangularTModule_atT,
    carlitzTModule_atT, DrinfeldModule.toTModule_atT, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_zero, mul_zero, zero_add, bcDr_atT]
private def dtDer0 {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FSP F K) :
    (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1)) → L) →ₗ[F] DerZ (triangularTModule F K ψ₁ ψ₂ δ) L where
  toFun v := ⟨Biderivation.ofMatrix (Matrix.of fun _ (j : Fin 2) ↦ if j = 0 then
    pfv F L (ψ₂.rank - 1) (sHd v) else pfv F L (ψ₁.rank - 1) (sTl v)), by
    rw [mem_derZeroSubmodule_iff, Biderivation.ofMatrix_X]; ext i j; fin_cases i
    fin_cases j <;> simp [diffConst_pfv]⟩
  map_add' _ _ := Subtype.ext (Biderivation.ext_atX (Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j <;> dsimp <;>
      simp only [Biderivation.ofMatrix_X, Matrix.of_apply, ↓reduceIte, Fin.reduceEq] <;>
      exact map_add (pfv F L _) _ _))
  map_smul' _ _ := Subtype.ext (Biderivation.ext_atX (Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j <;> dsimp <;>
      simp only [Biderivation.ofMatrix_X, Matrix.of_apply, ↓reduceIte, Fin.reduceEq] <;>
      exact map_smul (pfv F L _) _ _))
private def dtFwd {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FSP F K) :
    (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1)) → L) →ₗ[F] ExtZ (triangularTModule F K ψ₁ ψ₂ δ) L :=
  (derZeroInSubmodule _ _).mkQ.comp (dtDer0 L ψ₁ ψ₂ δ)
private def dtBwdMap {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FSP F K) (hr₁ : 2 ≤ ψ₁.rank)
    (hr₂ : 2 ≤ ψ₂.rank) :
    DerZ (triangularTModule F K ψ₁ ψ₂ δ) L →ₗ[F] (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1)) → L) where
  toFun β := Fin.addCases (fun i ↦ (remBC L ψ₂ hr₂ (β.1 Polynomial.X 0 0 -
    quotBC L ψ₁ hr₁ (β.1 Polynomial.X 0 1) * bcPoly F K L δ)).coeff (i.1 + 1))
    (fun j ↦ (remBC L ψ₁ hr₁ (β.1 Polynomial.X 0 1)).coeff (j.1 + 1))
  map_add' _ _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;>
    [simp [add_mul, add_sub_add_comm]; simp]
  map_smul' _ _ := by
    ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> [simp [← smul_sub]; simp]
private lemma dtBwd_ker {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FSP F K)
    (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank) {β : DerZ (triangularTModule F K ψ₁ ψ₂ δ) L}
    (hβ : β ∈ derZeroInSubmodule _ _) : dtBwdMap L ψ₁ ψ₂ δ hr₁ hr₂ β = 0 := by
  obtain ⟨U, hU⟩ := derIn_atX hβ; obtain ⟨h00, h01⟩ := tri_inner L ψ₁ ψ₂ δ U
  rw [← hU] at h00 h01
  have hq₁ : U 0 1 = quotBC L ψ₁ hr₁ (β.1 Polynomial.X 0 1) :=
    (eq_quotModDrinfeld_and_remModDrinfeld (bcDr L ψ₁) _ (p := β.1 Polynomial.X 0 1) (U 0 1) 0
      (by simp [(bcDr L ψ₁).rank_pos]) (by rw [h01, add_zero])).1
  have hr₁_eq : remBC L ψ₁ hr₁ (β.1 Polynomial.X 0 1) = 0 := by
    rw [h01]; exact remModDrinfeld_inner (bcDr L ψ₁) _ (U 0 1)
  have hr₀_eq : remBC L ψ₂ hr₂ (β.1 Polynomial.X 0 0 -
      quotBC L ψ₁ hr₁ (β.1 Polynomial.X 0 1) * bcPoly F K L δ) = 0 := by
    rw [show β.1 Polynomial.X 0 0 - quotBC L ψ₁ hr₁ (β.1 Polynomial.X 0 1) * bcPoly F K L δ =
      U 0 0 * (bcDr L ψ₂).atT - (C ((Algebra.algHom F K L) θ) + X) * U 0 0 from by
      rw [← hq₁, h00]; abel]; exact remModDrinfeld_inner (bcDr L ψ₂) _ (U 0 0)
  dsimp only [dtBwdMap, LinearMap.coe_mk, AddHom.coe_mk]; ext k
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;>
    simp only [Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, hr₀_eq, hr₁_eq, coeff_zero]
private def dtBwd {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FSP F K) (hr₁ : 2 ≤ ψ₁.rank)
    (hr₂ : 2 ≤ ψ₂.rank) :
    ExtZ (triangularTModule F K ψ₁ ψ₂ δ) L →ₗ[F] (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1)) → L) :=
  Submodule.liftQ (derZeroInSubmodule _ _) (dtBwdMap L ψ₁ ψ₂ δ hr₁ hr₂)
    (fun _ hβ ↦ dtBwd_ker L ψ₁ ψ₂ δ hr₁ hr₂ hβ)
private lemma dt_mem_derIn {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (δ : FSP F K)
    (w : Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1)) → L) (β : DerZ (triangularTModule F K ψ₁ ψ₂ δ) L)
    (u₀ u₁ : FSP F L)
    (h0 : pfv F L (ψ₂.rank - 1) (sHd w) - β.1 Polynomial.X 0 0 =
      u₀ * (bcDr L ψ₂).atT + u₁ * bcPoly F K L δ - (C ((Algebra.algHom F K L) θ) + X) * u₀)
    (h1 : pfv F L (ψ₁.rank - 1) (sTl w) - β.1 Polynomial.X 0 1 =
      u₁ * (bcDr L ψ₁).atT - (C ((Algebra.algHom F K L) θ) + X) * u₁) :
    ExtZeroOne.mk (dtDer0 L ψ₁ ψ₂ δ w) = ExtZeroOne.mk β := by
  rw [ExtZeroOne.mk_eq_mk_iff, mem_derInSubmodule_iff_atX]
  let U : Matrix (Fin 1) (Fin 2) (FSP F L) := Matrix.of fun _ j ↦ if j = 0 then u₀ else u₁
  obtain ⟨h00, h01⟩ := tri_inner L ψ₁ ψ₂ δ U; refine ⟨U, Matrix.ext fun i j ↦ ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · rw [h00]; simp only [dtDer0, LinearMap.coe_mk, AddHom.coe_mk, Biderivation.coe_sub,
      Pi.sub_apply, Matrix.sub_apply, Biderivation.ofMatrix_X, Matrix.of_apply, ↓reduceIte, U]
    exact h0
  · rw [h01]; simp only [dtDer0, LinearMap.coe_mk, AddHom.coe_mk, Biderivation.coe_sub,
      Pi.sub_apply, Matrix.sub_apply, Biderivation.ofMatrix_X, Matrix.of_apply, Fin.reduceEq,
      ↓reduceIte, U]; exact h1
end TriHelpers

/-- `dualTriangular ψ₁ ψ₂ δ` represents
$\mathrm{Ext}^1_{0,\tau}(\Upsilon(\psi_1, \psi_2, \delta), C)$ over all field extensions $L / K$
whenever $\mathrm{rk}\,\psi_1, \mathrm{rk}\,\psi_2 \ge 2$ and $\partial\delta = 0$
(`DDC.tex:431-524`). -/
theorem dualTriangular_representsDual {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (δ : FrobeniusSkewPoly F K) (hr₁ : 2 ≤ ψ₁.rank) (hr₂ : 2 ≤ ψ₂.rank)
    (hδ : diffConstAlgHom F K δ = 0) :
    RepresentsDual (triangularTModule F K ψ₁ ψ₂ δ) (dualTriangular ψ₁ ψ₂ δ) := by
  let Υ := triangularTModule F K ψ₁ ψ₂ δ
  let eEquiv (L : Type v) [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] :
      (Fin ((ψ₂.rank - 1) + (ψ₁.rank - 1)) → L) ≃+ ExtZ Υ L :=
    { toFun := dtFwd L ψ₁ ψ₂ δ, invFun := dtBwd L ψ₁ ψ₂ δ hr₁ hr₂
      left_inv := fun v ↦ by
        change dtBwdMap L ψ₁ ψ₂ δ hr₁ hr₂ (dtDer0 L ψ₁ ψ₂ δ v) = v
        have hd₁ := pfv_lt_bc ψ₁ hr₁ L (sTl v); have hd₂ := pfv_lt_bc ψ₂ hr₂ L (sHd v)
        have hq₁ : quotBC L ψ₁ hr₁ (pfv F L (ψ₁.rank - 1) (sTl v)) = 0 :=
          (eq_quotModDrinfeld_and_remModDrinfeld (bcDr L ψ₁) _ 0 _ hd₁ (by simp)).1.symm
        ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp only [dtBwdMap,
          LinearMap.coe_mk, AddHom.coe_mk, dtDer0, Fin.addCases_left, Fin.addCases_right,
          Biderivation.ofMatrix_X, Matrix.of_apply, Fin.reduceEq, ↓reduceIte]
        · rw [hq₁, zero_mul, sub_zero, remBC_eq_self L ψ₂ hr₂ hd₂, coeff_pfv]; simp [sHd, i.isLt]
        · rw [remBC_eq_self L ψ₁ hr₁ hd₁, coeff_pfv]; simp [sTl, j.isLt]
      right_inv := fun y ↦ ExtZeroOne.induction_on y fun β ↦ by
        let b₀ := β.1 Polynomial.X 0 0; let b₁ := β.1 Polynomial.X 0 1
        let u₁ := quotBC L ψ₁ hr₁ b₁; let u₀ := quotBC L ψ₂ hr₂ (b₀ - u₁ * bcPoly F K L δ)
        have hβmem := mem_derZeroSubmodule_iff.mp β.2
        have hβ0 : diffConstAlgHom F L b₀ = 0 ∧ diffConstAlgHom F L b₁ = 0 :=
          ⟨by simpa [b₀] using congrArg (fun M : Matrix (Fin 1) (Fin 2) L ↦ M 0 0) hβmem,
           by simpa [b₁] using congrArg (fun M : Matrix (Fin 1) (Fin 2) L ↦ M 0 1) hβmem⟩
        have hδ0 : diffConstAlgHom F L (bcPoly F K L δ) = 0 := by
          rw [diffConstAlgHom_baseChange, hδ, map_zero]
        change ExtZeroOne.mk (dtDer0 L ψ₁ ψ₂ δ (dtBwdMap L ψ₁ ψ₂ δ hr₁ hr₂ β)) = ExtZeroOne.mk β
        refine dt_mem_derIn L ψ₁ ψ₂ δ _ β (-u₀) (-u₁) ?_ ?_
        · simp only [dtBwdMap, LinearMap.coe_mk, AddHom.coe_mk, sHd_ac]
          change pfv F L (ψ₂.rank - 1) _ - b₀ = _
          rw [pfv_remBC ψ₂ hr₂ L (show diffConstAlgHom F L (b₀ - u₁ * bcPoly F K L δ) = 0 by
            simp [hβ0.1, hδ0]), quotBC_add_remBC L ψ₂ hr₂ (b₀ - u₁ * bcPoly F K L δ)]
          simp only [neg_mul, mul_neg]; dsimp [u₀]; abel
        · simp only [dtBwdMap, LinearMap.coe_mk, AddHom.coe_mk, sTl_ac]
          change pfv F L (ψ₁.rank - 1) _ - b₁ = _
          rw [pfv_remBC ψ₁ hr₁ L hβ0.2, quotBC_add_remBC L ψ₁ hr₁ b₁, neg_mul, mul_neg]
          dsimp [u₁]; abel
      map_add' := (dtFwd L ψ₁ ψ₂ δ).map_add }
  rw [representsDual_iff]
  refine ⟨fun L _ _ _ _ ↦ eEquiv L, fun L _ _ _ _ a v ↦ ?_, fun L₁ L₂ _ _ _ _ _ _ _ _ g v ↦ ?_⟩
  · refine equivariant_of_X L (dtFwd L ψ₁ ψ₂ δ) (fun w ↦ ?_) a v
    change ExtZeroOne.mk (dtDer0 L ψ₁ ψ₂ δ _) = Polynomial.X • ExtZeroOne.mk (dtDer0 L ψ₁ ψ₂ δ w)
    rw [ExtZeroOne.smul_mk]; let f := Algebra.algHom F K L
    let last₁ : Fin (ψ₁.rank - 1) := ⟨ψ₁.rank - 2, by omega⟩; let c : L := sTl w last₁
    let u₂ : FSP F L := C ((sHd w ⟨ψ₂.rank - 2, by omega⟩) ^ Nat.card F / f ψ₂.leadCoeff)
    let u₁ : FSP F L := C (c ^ Nat.card F / f ψ₁.leadCoeff)
    let u₀ := quotBC L ψ₂ hr₂ (-(C (c ^ Nat.card F / f ψ₁.leadCoeff) * bcPoly F K L δ))
    have hact₂ : sHd ((dualTriangular ψ₁ ψ₂ δ).pointAction L Polynomial.X w) =
        (dualDrinfeld ψ₂).pointAction L Polynomial.X (sHd w) +
          fun i ↦ evalLinearHom F K L (dualBideriv ψ₁ ψ₂ δ i last₁) c := funext fun i ↦ by
      simp only [sHd, Pi.add_apply, TModule.pointAction_X, TModule.matrixApply_apply,
        dualTriangular_atT, Fin.sum_univ_add, finBlockMatrix_castAdd_castAdd,
        finBlockMatrix_castAdd_natAdd]
      congr 1; exact Finset.sum_eq_single last₁ (fun j _ hj ↦ by
        have := j.isLt; have hne : j.1 ≠ ψ₁.rank - 2 := Fin.ext_iff.ne.mp hj
        simp [dualBideriv_eq_zero_of_ne_last ψ₁ ψ₂ δ i j (by omega)])
        (fun h ↦ absurd (Finset.mem_univ _) h)
    have hact₁ : sTl ((dualTriangular ψ₁ ψ₂ δ).pointAction L Polynomial.X w) =
        (dualDrinfeld ψ₁).pointAction L Polynomial.X (sTl w) := funext fun j ↦ by
      simp [TModule.matrixApply_apply, dualTriangular_atT, Fin.sum_univ_add, sTl]
    refine dt_mem_derIn L ψ₁ ψ₂ δ _ _ (-(u₂ + u₀)) (-u₁) ?_ ?_
    · simp only [Biderivation.smulPoly_apply, TModule.eval_X, carlitzTModule_atT,
        DrinfeldModule.toTModule_atT, Matrix.mul_apply, Fin.sum_univ_one, dtDer0, LinearMap.coe_mk,
        AddHom.coe_mk, Biderivation.ofMatrix_X, Matrix.of_apply, ↓reduceIte]
      rw [hact₂, map_add, show pfv F L (ψ₂.rank - 1) (fun i ↦ evalLinearHom F K L
        (dualBideriv ψ₁ ψ₂ δ i last₁) c) = remBC L ψ₂ hr₂ _ from
        dualBideriv_eval_spec ψ₁ ψ₂ δ hr₁ hr₂ hδ L c, quotBC_add_remBC L ψ₂ hr₂ _,
        add_sub_right_comm, dd_actX_sub L ψ₂ hr₂]
      simp only [neg_add, neg_mul, mul_neg, add_mul, mul_add]; dsimp [u₀, u₁, u₂, f, bcPoly]; abel
    · simp only [Biderivation.smulPoly_apply, TModule.eval_X, carlitzTModule_atT,
        DrinfeldModule.toTModule_atT, Matrix.mul_apply, Fin.sum_univ_one, dtDer0, LinearMap.coe_mk,
        AddHom.coe_mk, Biderivation.ofMatrix_X, Matrix.of_apply, Fin.reduceEq, ↓reduceIte]
      rw [hact₁]; exact dd_actX_sub L ψ₁ hr₁ (sTl w)
  · change ExtZeroOne.mk (dtDer0 L₂ ψ₁ ψ₂ δ (g ∘ v)) =
      ExtZeroOne.mapFieldHom Υ g (ExtZeroOne.mk (dtDer0 L₁ ψ₁ ψ₂ δ v))
    rw [ExtZeroOne.mapFieldHom_mk]; exact extZ_mk_eq_atX L₂ (Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j <;> { simp [dtDer0, bc_pfv]; rfl })

/-- Invariance of the Cartier--Nishi / Weil--Barsotti property `CartierNishi` under $t$-module
isomorphism (`TModule.Equiv`). -/
theorem CartierNishi.ofEquiv {θ : K} {d₁ d₂ : ℕ} {Φ : TModule F K θ d₁}
    {Ψ : TModule F K θ d₂} (e : TModule.Equiv Φ Ψ) (hΨ : CartierNishi F K Ψ) :
    CartierNishi F K Φ := by
  rw [cartierNishi_iff] at hΨ ⊢
  rcases hΨ with ⟨m₁, m₂, mE, s, Ψdual, ΨdblDual, E, ι, π, hDual, hDblDual, ⟨eDbl⟩, hExtOne, hSES⟩
  rcases (TModule.isShortExact_iff ι π).mp hSES with ⟨hcomp, hL⟩
  refine ⟨m₁, m₂, mE, s, Ψdual, ΨdblDual, E, ι.comp e.toHom, π,
    RepresentsDual.ofEquiv e (TModule.Equiv.refl Ψdual) hDual, hDblDual, ⟨eDbl.trans e.symm⟩,
    hExtOne, (TModule.isShortExact_iff _ _).mpr ⟨by
      simp [TModule.Hom.comp_mat, ← Matrix.mul_assoc, hcomp], fun L _ _ _ _ ↦ ?_⟩⟩
  obtain ⟨hinj, hsurj, hrange⟩ := hL L
  have hle (x) : e.invHom.apply L (e.toHom.apply L x) = x := by
    simp [← TModule.matrixApply_mul, e.left_inv, TModule.matrixApply_one]
  have hri (y) : e.toHom.apply L (e.invHom.apply L y) = y := by
    simp [← TModule.matrixApply_mul, e.right_inv, TModule.matrixApply_one]
  refine ⟨fun x y hxy ↦ by
    rw [TModule.Hom.apply_comp, TModule.Hom.apply_comp] at hxy
    rw [← hle x, ← hle y, hinj hxy], hsurj, Set.ext fun z ↦ ?_⟩
  simp only [Set.mem_range, TModule.Hom.apply_comp]
  exact ⟨fun ⟨x, hx⟩ ↦ hrange ▸ ⟨_, hx⟩,
    fun hz ↦ by rcases hrange.symm ▸ hz with ⟨y, rfl⟩; exact ⟨e.invHom.apply L y, by rw [hri]⟩⟩

end TriangularDualRep
end Papers.arxiv_2606_14399
end
