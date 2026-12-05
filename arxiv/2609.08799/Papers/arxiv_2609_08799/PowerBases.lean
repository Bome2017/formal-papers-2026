module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08799.CharPoly
public import Papers.arxiv_2609_08799.CommonPower

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjusting Bases Using Powers for Conjugate `(m, q)`-ary Partitions

This file formalizes Proposition 6.2 and Example 6.3 of Dietz, Flowers, and Lockard (2026),
*A study of m-ary partitions whose conjugates are q-ary* (`arXiv:2609.08799`), establishing the
canonical bijection between `ConjAryPartition (m ^ a) (q ^ b)` and `(a, b)`-dilated `(m, q)`-ary
partitions, together with the non-self-conjugate CMP / `(m ^ a, m)` / `(m, m ^ a)` family in
Example 6.3.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.dilateOps`,
  `Papers.arxiv_2609_08799.ConjAryPartition.IsPowerDilated`,
  `Papers.arxiv_2609_08799.ConjAryPartition.isPowerDilated_iff_blocks`,
  `Papers.arxiv_2609_08799.ConjAryPartition.isPowerDilated_iff_dvd_blocks`,
  `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_dilateOps`,
  `Papers.arxiv_2609_08799.ConjAryPartition.powerBaseEquiv`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_4_4_to_2_2_pow`: operator dilation,
  characteristic-polynomial substitution, and the canonical `Equiv` between
  `ConjAryPartition (m ^ a) (q ^ b)` and `(a, b)`-dilated partitions in `ConjAryPartition m q`
  (Proposition 6.2).
- `Papers.arxiv_2609_08799.ConjAryPartition.repMR`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example63_partial_size`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example63_cmp_size`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example63_cmp_not_selfConj`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example63_conjugate_pair`: the
  `(M^a R^a)^(m - 1) M^a R` non-self-conjugate CMP family of `m ^ (a * m + 1)` and its conjugate
  `(m ^ a, m)` / `(m, m ^ a)` pair (Example 6.3).

## Source correspondence

- Proposition 6.2 (lines 1027–1035): `dilateOps`, `IsPowerDilated`, `isPowerDilated_iff_blocks`,
  `isPowerDilated_iff_dvd_blocks`, `charPoly_dilateOps`, `powerBaseEquiv`, `powerBaseEquiv_size`,
  `example_4_4_to_2_2_pow`.
- Example 6.3 (lines 1039–1056): `repMR`, `example63_partial_size`, `example63_cmp_size`,
  `example63_cmp_not_selfConj`, `example63_conjugate_pair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section PowerDilation

/-- Replace each `M` operator by `M^a` and each `R` operator by `R^b`. -/
def dilateOps (a b : ℕ) : List RMOp → List RMOp
  | [] => []
  | .M :: ops => List.replicate a .M ++ dilateOps a b ops
  | .R :: ops => List.replicate b .R ++ dilateOps a b ops

@[simp]
theorem dilateOps_nil (a b : ℕ) : dilateOps a b [] = [] := by rw [dilateOps]

@[simp]
theorem dilateOps_cons_M (a b : ℕ) (ops : List RMOp) :
    dilateOps a b (.M :: ops) = List.replicate a .M ++ dilateOps a b ops := by rw [dilateOps]

@[simp]
theorem dilateOps_cons_R (a b : ℕ) (ops : List RMOp) :
    dilateOps a b (.R :: ops) = List.replicate b .R ++ dilateOps a b ops := by rw [dilateOps]

/-- `dilateOps` distributes over list append. -/
theorem dilateOps_append (a b : ℕ) (ops₁ ops₂ : List RMOp) :
    dilateOps a b (ops₁ ++ ops₂) = dilateOps a b ops₁ ++ dilateOps a b ops₂ := by
  induction ops₁ with
  | nil => simp
  | cons op ops₁ ih =>
    cases op with
    | M => simp [ih, List.append_assoc]
    | R => simp [ih, List.append_assoc]

/-- `dilateOps` distributes over `List.replicate`. -/
theorem dilateOps_replicate_M (a b s : ℕ) :
    dilateOps a b (List.replicate s .M) = List.replicate (a * s) .M := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.replicate_succ, dilateOps_cons_M, ih, ← List.replicate_add, Nat.mul_succ, add_comm]

/-- `dilateOps` distributes over `List.replicate` for `RMOp.R`. -/
theorem dilateOps_replicate_R (a b t : ℕ) :
    dilateOps a b (List.replicate t .R) = List.replicate (b * t) .R := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ, dilateOps_cons_R, ih, ← List.replicate_add, Nat.mul_succ, add_comm]

/-- On block lists, `dilateOps a b (blocksToOps bs)` scales each `(s_i, t_i)` to
`(a * s_i, b * t_i)`. -/
theorem dilateOps_blocksToOps (a b : ℕ) (bs : List (ℕ × ℕ)) :
    dilateOps a b (blocksToOps bs) =
      blocksToOps (bs.map fun p ↦ (a * p.1, b * p.2)) := by
  induction bs with
  | nil => simp
  | cons p bs ih =>
    rcases p with ⟨s, t⟩
    simp [blocksToOps_cons, dilateOps_append, dilateOps_replicate_M, dilateOps_replicate_R, ih]

@[simp]
theorem dilateOps_count_M (a b : ℕ) (ops : List RMOp) :
    (dilateOps a b ops).count .M = a * ops.count .M := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    cases op with
    | M =>
      rw [dilateOps_cons_M, List.count_append, ih, List.count_cons_self,
        show (List.replicate a RMOp.M).count .M = a by rw [List.count_replicate]; rfl]
      ring
    | R =>
      rw [dilateOps_cons_R, List.count_append, ih, List.count_cons_of_ne (by decide),
        show (List.replicate b RMOp.R).count .M = 0 by rw [List.count_replicate]; rfl, zero_add]

@[simp]
theorem dilateOps_count_R (a b : ℕ) (ops : List RMOp) :
    (dilateOps a b ops).count .R = b * ops.count .R := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    cases op with
    | M =>
      rw [dilateOps_cons_M, List.count_append, ih, List.count_cons_of_ne (by decide),
        show (List.replicate a RMOp.M).count .R = 0 by rw [List.count_replicate]; rfl, zero_add]
    | R =>
      rw [dilateOps_cons_R, List.count_append, ih, List.count_cons_self,
        show (List.replicate b RMOp.R).count .R = b by rw [List.count_replicate]; rfl]
      ring

/-- When `1 ≤ a` and `1 ≤ b`, `dilateOps a b` is injective on `List RMOp`. -/
theorem dilateOps_injective {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Function.Injective (dilateOps a b) := by
  intro ops₁ ops₂ h
  induction ops₁ generalizing ops₂ with
  | nil =>
    cases ops₂ with
    | nil => rfl
    | cons op₂ ops₂ =>
      cases op₂ with
      | M =>
        obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        simp [List.replicate_succ] at h
      | R =>
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        simp [List.replicate_succ] at h
  | cons op₁ ops₁ ih =>
    cases ops₂ with
    | nil =>
      cases op₁ with
      | M =>
        obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        simp [List.replicate_succ] at h
      | R =>
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        simp [List.replicate_succ] at h
    | cons op₂ ops₂ =>
      cases op₁ <;> cases op₂
      · rw [dilateOps_cons_R, dilateOps_cons_R] at h
        exact congrArg (.R :: ·) (ih (List.append_cancel_left h))
      · obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        rw [dilateOps_cons_R, dilateOps_cons_M, ha', hb', List.replicate_succ,
          List.replicate_succ, List.cons_append, List.cons_append] at h
        cases h
      · obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        rw [dilateOps_cons_M, dilateOps_cons_R, ha', hb', List.replicate_succ,
          List.replicate_succ, List.cons_append, List.cons_append] at h
        cases h
      · rw [dilateOps_cons_M, dilateOps_cons_M] at h
        exact congrArg (.M :: ·) (ih (List.append_cancel_left h))

/-- Predicate on `ConjAryPartition m q` characterizing partitions of the form
`M^{a s_k} R^{b t_k} ... M^{a s_1} R^{b t_1} (1)_m`. -/
@[expose]
def IsPowerDilated {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (a b : ℕ)
    (ν : ConjAryPartition m q) : Prop :=
  ∃ ops : List RMOp, ν = applyRM hm hq (dilateOps a b ops) (trivial m q)

private lemma isCanonicalBlocks_map_scale {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {bs : List (ℕ × ℕ)} (hcan : IsCanonicalBlocks bs) :
    IsCanonicalBlocks (bs.map fun p ↦ (a * p.1, b * p.2)) := by
  rw [isCanonicalBlocks_iff_forall] at hcan ⊢
  refine ⟨by simp [hcan.1], fun i hi ↦ ?_⟩
  have hi' : i + 1 < bs.length := by simpa using hi
  have hpair := hcan.2 i hi'
  simp only [List.getElem_map]
  exact ⟨Nat.mul_pos (by omega) hpair.1, Nat.mul_pos (by omega) hpair.2⟩

/-- `IsPowerDilated` in terms of canonical scaled block sequences
`M^{a s_k} R^{b t_k} ... M^{a s_1} R^{b t_1} (1)_m`. -/
theorem isPowerDilated_iff_blocks {m q a b : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (ν : ConjAryPartition m q) :
    IsPowerDilated hm hq a b ν ↔
      ∃ bs : List (ℕ × ℕ), IsCanonicalBlocks bs ∧
        ν = applyRM hm hq (blocksToOps (bs.map fun p ↦ (a * p.1, b * p.2))) (trivial m q) := by
  constructor
  · rintro ⟨ops, rfl⟩
    refine ⟨opsToBlocks ops, isCanonicalBlocks_opsToBlocks ops, ?_⟩
    rw [← dilateOps_blocksToOps, blocksToOps_opsToBlocks]
  · rintro ⟨bs, _, rfl⟩
    exact ⟨blocksToOps bs, by rw [dilateOps_blocksToOps]⟩

/-- Characterization of `IsPowerDilated` via divisibility of all block exponents in
`opsToBlocks (genSeq hm hq ν)`. -/
theorem isPowerDilated_iff_dvd_blocks {m q a b : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ν : ConjAryPartition m q) :
    IsPowerDilated hm hq a b ν ↔
      ∀ p ∈ opsToBlocks (genSeq hm hq ν), a ∣ p.1 ∧ b ∣ p.2 := by
  constructor
  · rintro ⟨ops, rfl⟩ p hp
    rw [genSeq_applyRM] at hp
    have hcan : IsCanonicalBlocks ((opsToBlocks ops).map fun q ↦ (a * q.1, b * q.2)) :=
      isCanonicalBlocks_map_scale ha hb (isCanonicalBlocks_opsToBlocks ops)
    have heq : opsToBlocks (dilateOps a b ops) =
        (opsToBlocks ops).map fun q ↦ (a * q.1, b * q.2) := by
      conv_lhs => rw [← blocksToOps_opsToBlocks ops, dilateOps_blocksToOps]
      exact opsToBlocks_blocksToOps hcan
    rw [heq, List.mem_map] at hp
    obtain ⟨q, _, rfl⟩ := hp
    exact ⟨dvd_mul_right a q.1, dvd_mul_right b q.2⟩
  · intro hdvd
    let bs := (opsToBlocks (genSeq hm hq ν)).map fun p ↦ (p.1 / a, p.2 / b)
    refine ⟨blocksToOps bs, ?_⟩
    have hmap : bs.map (fun p ↦ (a * p.1, b * p.2)) = opsToBlocks (genSeq hm hq ν) := by
      dsimp only [bs]
      rw [List.map_map]
      calc
        List.map (fun p ↦ (a * (p.1 / a), b * (p.2 / b))) (opsToBlocks (genSeq hm hq ν))
            = List.map id (opsToBlocks (genSeq hm hq ν)) := by
              refine List.map_congr_left fun p hp ↦ ?_
              have hdiv := hdvd p hp
              exact Prod.ext (Nat.mul_div_cancel' hdiv.1) (Nat.mul_div_cancel' hdiv.2)
        _ = opsToBlocks (genSeq hm hq ν) := List.map_id _
    rw [dilateOps_blocksToOps, hmap, blocksToOps_opsToBlocks, applyRM_genSeq]

/-- Ring homomorphism substituting `mVar ↦ mVar ^ a` and `qVar ↦ qVar ^ b` in `ℤ[m, q]`. -/
noncomputable def powSubstHom (a b : ℕ) : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) ![mVar ^ a, qVar ^ b]

@[simp]
theorem powSubstHom_mVar (a b : ℕ) : powSubstHom a b mVar = mVar ^ a := by
  change powSubstHom a b (MvPolynomial.X 0) = mVar ^ a
  simp [powSubstHom]

@[simp]
theorem powSubstHom_qVar (a b : ℕ) : powSubstHom a b qVar = qVar ^ b := by
  change powSubstHom a b (MvPolynomial.X 1) = qVar ^ b
  simp [powSubstHom]

/-- Characteristic-polynomial relation for Proposition 6.2: substituting `(m^a, q^b)` for
`(m, q)` in `χ(ops)` yields `χ(dilateOps a b ops)`. -/
theorem charPoly_dilateOps (a b : ℕ) (ops : List RMOp) :
    powSubstHom a b (charPoly ops) = charPoly (dilateOps a b ops) := by
  induction ops with
  | nil => simp [powSubstHom]
  | cons op ops ih =>
    cases op with
    | R =>
      rw [charPoly_cons_R, map_mul, powSubstHom_qVar, ih, dilateOps_cons_R,
        charPoly_replicate_R_append]
    | M =>
      rw [charPoly_cons_M, map_sub, map_add, map_pow, map_pow, powSubstHom_mVar, ih,
        dilateOps_cons_M, charPoly_replicate_M_append, dilateOps_count_M]
      have h1 : (mVar ^ a) ^ (ops.count .M + 1) = mVar ^ (a * ops.count .M + a) := by
        rw [← pow_mul, mul_add, mul_one]
      have h2 : (mVar ^ a) ^ ops.count .M = mVar ^ (a * ops.count .M) := by rw [← pow_mul]
      rw [h1, h2]

/-- Evaluating `powSubstHom a b p` at `![m, q]` equals evaluating `p` at `![m ^ a, q ^ b]`. -/
theorem eval_powSubstHom (m q : ℤ) (a b : ℕ) (p : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.eval ![m, q] (powSubstHom a b p) = MvPolynomial.eval ![m ^ a, q ^ b] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [powSubstHom]
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X p i ih =>
    fin_cases i
    · change MvPolynomial.eval ![m, q] (powSubstHom a b (p * mVar)) =
          MvPolynomial.eval ![m ^ a, q ^ b] (p * mVar)
      simp [map_mul, ih]
    · change MvPolynomial.eval ![m, q] (powSubstHom a b (p * qVar)) =
          MvPolynomial.eval ![m ^ a, q ^ b] (p * qVar)
      simp [map_mul, ih]

/-- Proposition 6.2 (size preservation): `dilateOps a b ops (1)_m` in base `(m, q)` partitions the
exact same integer as `ops (1)_{m^a}` in base `(m^a, q^b)`. -/
theorem size_applyRM_dilateOps {m q a b : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ops : List RMOp) :
    (applyRM hm hq (dilateOps a b ops) (trivial m q)).size =
      (applyRM (two_le_pow_of_pos hm ha) (two_le_pow_of_pos hq hb) ops
        (trivial (m ^ a) (q ^ b))).size := by
  have hev1 := eval_charPoly hm hq (dilateOps a b ops)
  have hev2 := eval_charPoly (two_le_pow_of_pos hm ha) (two_le_pow_of_pos hq hb) ops
  rw [← charPoly_dilateOps, eval_powSubstHom] at hev1
  push_cast at hev1 hev2
  exact Int.ofNat.inj (hev1.symm.trans hev2)

/-- Proposition 6.2 (one-to-one correspondence): canonical `Equiv` between
`ConjAryPartition (m ^ a) (q ^ b)` and `(a, b)`-dilated partitions in `ConjAryPartition m q`. -/
@[expose]
noncomputable def powerBaseEquiv {m q a b : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    ConjAryPartition (m ^ a) (q ^ b) ≃
      { ν : ConjAryPartition m q // IsPowerDilated hm hq a b ν } where
  toFun μ :=
    ⟨applyRM hm hq (dilateOps a b (genSeq (two_le_pow_of_pos hm ha)
      (two_le_pow_of_pos hq hb) μ)) (trivial m q), ⟨_, rfl⟩⟩
  invFun ν :=
    applyRM (two_le_pow_of_pos hm ha) (two_le_pow_of_pos hq hb)
      (Classical.choose ν.2) (trivial (m ^ a) (q ^ b))
  left_inv μ := by
    set hma := two_le_pow_of_pos hm ha
    set hqb := two_le_pow_of_pos hq hb
    have hch := Classical.choose_spec
      (⟨genSeq hma hqb μ, rfl⟩ : IsPowerDilated hm hq a b
        (applyRM hm hq (dilateOps a b (genSeq hma hqb μ)) (trivial m q)))
    have hinj := dilateOps_injective ha hb (applyRM_trivial_inj hm hq hch)
    dsimp only
    rw [← hinj, applyRM_genSeq]
  right_inv ν := by
    apply Subtype.ext
    set hma := two_le_pow_of_pos hm ha
    set hqb := two_le_pow_of_pos hq hb
    dsimp only
    rw [genSeq_applyRM, ← Classical.choose_spec ν.2]

@[simp]
theorem powerBaseEquiv_apply_val {m q a b : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (μ : ConjAryPartition (m ^ a) (q ^ b)) :
    (powerBaseEquiv hm hq ha hb μ).1 =
      applyRM hm hq (dilateOps a b (genSeq (two_le_pow_of_pos hm ha)
        (two_le_pow_of_pos hq hb) μ)) (trivial m q) := by
  simp [powerBaseEquiv]

/-- `powerBaseEquiv` preserves partition size. -/
theorem powerBaseEquiv_size {m q a b : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (μ : ConjAryPartition (m ^ a) (q ^ b)) :
    (powerBaseEquiv hm hq ha hb μ).1.size = μ.size := by
  rw [powerBaseEquiv_apply_val, size_applyRM_dilateOps hm hq ha hb, applyRM_genSeq]

/-- `powerBaseEquiv` acts by substituting `m ↦ m ^ a, q ↦ q ^ b` on characteristic polynomials. -/
theorem powerBaseEquiv_charPoly {m q a b : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (μ : ConjAryPartition (m ^ a) (q ^ b)) :
    charPoly (genSeq hm hq (powerBaseEquiv hm hq ha hb μ).1) =
      powSubstHom a b (charPoly (genSeq (two_le_pow_of_pos hm ha)
        (two_le_pow_of_pos hq hb) μ)) := by
  rw [powerBaseEquiv_apply_val, genSeq_applyRM, charPoly_dilateOps]

/-- Concrete illustration from Section 6: `(MR)^4` in `(4, 4)` maps under `powerBaseEquiv`
(`a = 2, b = 2`) to `(M^2 R^2)^4` in `(2, 2)`, both partitioning `4 ^ 5 = 2 ^ 10 = 1024`. -/
theorem example_4_4_to_2_2_pow :
    let ops4 := [.M, .R, .M, .R, .M, .R, .M, .R]
    let μ4 : ConjAryPartition (2 ^ 2) (2 ^ 2) :=
      applyRM (two_le_pow_of_pos (by omega : 2 ≤ 2) (by omega : 1 ≤ 2))
        (two_le_pow_of_pos (by omega : 2 ≤ 2) (by omega : 1 ≤ 2)) ops4 (trivial (2 ^ 2) (2 ^ 2))
    let ν2 := (powerBaseEquiv (m := 2) (q := 2) (a := 2) (b := 2)
      (by omega) (by omega) (by omega) (by omega) μ4).1
    μ4.size = 4 ^ 5 ∧ ν2.size = 2 ^ 10 ∧
      genSeq (by omega) (by omega) ν2 =
        [.M, .M, .R, .R, .M, .M, .R, .R, .M, .M, .R, .R, .M, .M, .R, .R] := by
  dsimp only
  set hm4 := two_le_pow_of_pos (by omega : 2 ≤ 2) (by omega : 1 ≤ 2)
  set hq4 := two_le_pow_of_pos (by omega : 2 ≤ 2) (by omega : 1 ≤ 2)
  set ops4 := [RMOp.M, .R, .M, .R, .M, .R, .M, .R]
  set μ4 := applyRM hm4 hq4 ops4 (trivial (2 ^ 2) (2 ^ 2))
  have hμ4_sz : μ4.size = 4 ^ 5 := by
    have hev := eval_charPoly hm4 hq4 ops4
    have h4 : (applyRM hm4 hq4 ops4 (trivial (2 ^ 2) (2 ^ 2))).size =
        ((MvPolynomial.eval ![((2 ^ 2 : ℕ) : ℤ), ((2 ^ 2 : ℕ) : ℤ)]
          (charPoly ops4)).toNat) := by
      rw [hev]; simp
    rw [h4]
    have hpoly : charPoly ops4 =
        qVar * (qVar * (qVar * (qVar * 1 + mVar ^ 1 - mVar ^ 0) + mVar ^ 2 - mVar ^ 1) +
          mVar ^ 3 - mVar ^ 2) + mVar ^ 4 - mVar ^ 3 := by
      simp [ops4]
    rw [hpoly]
    norm_num
  have hν2_sz : (powerBaseEquiv (m := 2) (q := 2) (a := 2) (b := 2)
      (by omega) (by omega) (by omega) (by omega) μ4).1.size = 2 ^ 10 := by
    rw [powerBaseEquiv_size, hμ4_sz]
    norm_num
  have hseq : genSeq (by omega) (by omega)
      (powerBaseEquiv (m := 2) (q := 2) (a := 2) (b := 2)
        (by omega) (by omega) (by omega) (by omega) μ4).1 =
      [.M, .M, .R, .R, .M, .M, .R, .R, .M, .M, .R, .R, .M, .M, .R, .R] := by
    rw [powerBaseEquiv_apply_val, genSeq_applyRM, genSeq_applyRM]
    rfl
  exact ⟨hμ4_sz, hν2_sz, hseq⟩

end PowerDilation

section Example63

/-- Repeat the block `M^a R^b` `r` times: `(M^a R^b)^r`. -/
def repMR (a b : ℕ) : ℕ → List RMOp
  | 0 => []
  | r + 1 => List.replicate a .M ++ List.replicate b .R ++ repMR a b r

@[simp]
theorem repMR_zero (a b : ℕ) : repMR a b 0 = [] := by rw [repMR]

@[simp]
theorem repMR_succ (a b r : ℕ) :
    repMR a b (r + 1) = List.replicate a .M ++ List.replicate b .R ++ repMR a b r := by
  rw [repMR]

private lemma repMR_add (a b r₁ r₂ : ℕ) :
    repMR a b (r₁ + r₂) = repMR a b r₁ ++ repMR a b r₂ := by
  induction r₁ with
  | zero => simp
  | succ r₁ ih => simp [Nat.succ_add, repMR_succ, ih, List.append_assoc]

private lemma repMR_succ_right (a b r : ℕ) :
    repMR a b (r + 1) = repMR a b r ++ List.replicate a .M ++ List.replicate b .R := by
  rw [repMR_add]; simp [List.append_assoc]

private lemma repMR_count_M (a b r : ℕ) : (repMR a b r).count .M = r * a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [repMR_succ, List.count_append, List.count_append,
      show (List.replicate a RMOp.M).count .M = a by rw [List.count_replicate]; rfl,
      show (List.replicate b RMOp.R).count .M = 0 by rw [List.count_replicate]; rfl,
      add_zero, ih]
    ring

private lemma repMR_reverse_swap (a r : ℕ) :
    (repMR a a r).reverse.map RMOp.swap = repMR a a r := by
  induction r with
  | zero => simp
  | succ r ih =>
    conv_lhs => rw [repMR_succ]
    rw [List.reverse_append, List.reverse_append, List.map_append, List.map_append,
      List.reverse_replicate, List.reverse_replicate, List.map_replicate, List.map_replicate,
      RMOp.swap_M, RMOp.swap_R, ih, repMR_succ_right, List.append_assoc]

private lemma repMR_1_a_reverse_swap (a b r : ℕ) :
    (repMR a b r).reverse.map RMOp.swap = repMR b a r := by
  induction r with
  | zero => simp
  | succ r ih =>
    conv_lhs => rw [repMR_succ]
    rw [List.reverse_append, List.reverse_append, List.map_append, List.map_append,
      List.reverse_replicate, List.reverse_replicate, List.map_replicate, List.map_replicate,
      RMOp.swap_M, RMOp.swap_R, ih, repMR_succ_right, List.append_assoc]

private lemma dilateOps_repMR (a b c d r : ℕ) :
    dilateOps c d (repMR a b r) = repMR (c * a) (d * b) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [repMR_succ, dilateOps_append, dilateOps_append, dilateOps_replicate_M,
      dilateOps_replicate_R, ih, repMR_succ]

private lemma eval_example63_partial (m : ℤ) (a : ℕ) : ∀ k : ℕ, 1 ≤ k →
    let ops := repMR a a (k - 1) ++ List.replicate a .M ++ [.R]
    MvPolynomial.eval ![m, m] (charPoly ops) =
      (k : ℤ) * m ^ (k * a) + m ^ ((k - 1) * a + 1) - (k : ℤ) * m ^ ((k - 1) * a)
  | 0, hk => by omega
  | 1, _ => by
    simp only [Nat.sub_self, repMR_zero, List.nil_append, Nat.cast_one, one_mul, zero_mul,
      zero_add, pow_one, pow_zero]
    have h := charPoly_replicate_M_append_R a 1
    have hev := congrArg (MvPolynomial.eval ![m, m]) h
    simp only [map_sub, map_add, map_pow, map_one, pow_one, eval_mVar, eval_qVar] at hev
    rw [show List.replicate a RMOp.M ++ [.R] = List.replicate a RMOp.M ++ List.replicate 1 .R by
      rfl, hev]
    ring
  | k + 2, _ => by
    have ih := eval_example63_partial m a (k + 1) (by omega)
    dsimp only at ih ⊢
    set tail := repMR a a k ++ List.replicate a .M ++ [.R]
    have htail_M : tail.count .M = (k + 1) * a := by
      simp [tail, List.count_append, repMR_count_M,
        show (List.replicate a RMOp.M).count .M = a by rw [List.count_replicate]; rfl,
        show ([RMOp.R] : List RMOp).count .M = 0 by rfl]
      ring
    have hsplit : repMR a a (k + 1) ++ List.replicate a .M ++ [.R] =
        List.replicate a .M ++ (List.replicate a .R ++ tail) := by
      rw [repMR_succ]
      simp [tail, List.append_assoc]
    have hsub1 : k + 2 - 1 = k + 1 := by omega
    rw [hsub1, hsplit, charPoly_replicate_M_append, charPoly_replicate_R_append, List.count_append,
      show (List.replicate a RMOp.R).count .M = 0 by rw [List.count_replicate]; rfl,
      zero_add, htail_M]
    simp only [map_sub, map_add, map_mul, map_pow, eval_mVar, eval_qVar]
    have hsub0 : k + 1 - 1 = k := by omega
    rw [hsub0] at ih
    change MvPolynomial.eval ![m, m] (charPoly tail) =
        ((k + 1 : ℕ) : ℤ) * m ^ ((k + 1) * a) + m ^ (k * a + 1) -
          ((k + 1 : ℕ) : ℤ) * m ^ (k * a) at ih
    rw [ih]
    have he1 : m ^ a * m ^ ((k + 1) * a) = m ^ ((k + 2) * a) := by
      rw [← pow_add]; congr 1; ring
    have he2 : m ^ a * m ^ (k * a + 1) = m ^ ((k + 1) * a + 1) := by
      rw [← pow_add]; congr 1; ring
    have he3 : m ^ a * m ^ (k * a) = m ^ ((k + 1) * a) := by
      rw [← pow_add]; congr 1; ring
    have he4 : m ^ ((k + 1) * a + a) = m ^ ((k + 2) * a) := by
      congr 1; ring
    push_cast
    calc
      m ^ a * ((↑k + 1) * m ^ ((k + 1) * a) + m ^ (k * a + 1) - (↑k + 1) * m ^ (k * a)) +
          m ^ ((k + 1) * a + a) - m ^ ((k + 1) * a)
          = (↑k + 1) * (m ^ a * m ^ ((k + 1) * a)) + m ^ a * m ^ (k * a + 1) -
            (↑k + 1) * (m ^ a * m ^ (k * a)) + m ^ ((k + 1) * a + a) - m ^ ((k + 1) * a) := by
            ring
      _ = (↑k + 2) * m ^ ((k + 2) * a) + m ^ ((k + 1) * a + 1) -
            (↑k + 2) * m ^ ((k + 1) * a) := by
          rw [he1, he2, he3, he4]; ring

/-- Example 6.3 (inductive size formula): for `m ≥ 2` and `k ≥ 1`, `(M^a R^a)^(k - 1) M^a R (1)_m`
generates a CMP of `k * m ^ (k * a) + m ^ ((k - 1) * a + 1) - k * m ^ ((k - 1) * a)`. -/
theorem example63_partial_size {m a k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (applyRM hm hm (repMR a a (k - 1) ++ List.replicate a .M ++ [.R]) (trivial m m)).size =
      k * m ^ (k * a) + m ^ ((k - 1) * a + 1) - k * m ^ ((k - 1) * a) := by
  have hev := eval_charPoly hm hm (repMR a a (k - 1) ++ List.replicate a .M ++ [.R])
  rw [eval_example63_partial (m : ℤ) a k hk] at hev
  have hle : k * m ^ ((k - 1) * a) ≤ k * m ^ (k * a) + m ^ ((k - 1) * a + 1) :=
    le_trans (Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right a (by omega)))) (Nat.le_add_right _ _)
  have hZ : ((applyRM hm hm (repMR a a (k - 1) ++ List.replicate a .M ++ [.R])
      (trivial m m)).size : ℤ) =
      ((k * m ^ (k * a) + m ^ ((k - 1) * a + 1) - k * m ^ ((k - 1) * a) : ℕ) : ℤ) := by
    rw [← hev]; push_cast [hle]; rfl
  exact Int.ofNat.inj hZ

/-- Example 6.3 (`k = m` CMPs): both `(M^a R^a)^(m - 1) M^a R (1)_m` and its conjugate
`M R^a (M^a R^a)^(m - 1) (1)_m` generate CMPs of `m ^ (a * m + 1)`. -/
theorem example63_cmp_size {m a : ℕ} (hm : 2 ≤ m) :
    let ops := repMR a a (m - 1) ++ List.replicate a .M ++ [.R]
    let μ := applyRM hm hm ops (trivial m m)
    let μ' := applyRM hm hm ([.M] ++ List.replicate a .R ++ repMR a a (m - 1)) (trivial m m)
    μ.conjugate = μ' ∧ μ.size = m ^ (a * m + 1) ∧ μ'.size = m ^ (a * m + 1) := by
  dsimp only
  set ops := repMR a a (m - 1) ++ List.replicate a .M ++ [.R]
  have hrev : ops.reverse.map RMOp.swap = [.M] ++ List.replicate a .R ++ repMR a a (m - 1) := by
    simp only [ops, List.reverse_append, List.map_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.map_cons, List.map_nil, RMOp.swap_R, List.reverse_replicate,
      List.map_replicate, RMOp.swap_M, repMR_reverse_swap, List.append_assoc]
  have hconj : (applyRM hm hm ops (trivial m m)).conjugate =
      applyRM hm hm ([.M] ++ List.replicate a .R ++ repMR a a (m - 1)) (trivial m m) := by
    rw [conjugate_applyRM_trivial, hrev]
  have hsz : (applyRM hm hm ops (trivial m m)).size = m ^ (a * m + 1) := by
    have hev := eval_charPoly hm hm ops
    rw [eval_example63_partial (m : ℤ) a m (by omega)] at hev
    have hm_mul : (m : ℤ) * (m : ℤ) ^ ((m - 1) * a) = (m : ℤ) ^ ((m - 1) * a + 1) :=
      (by rw [pow_succ, mul_comm] : (m : ℤ) ^ ((m - 1) * a + 1) = _).symm
    have hma : (m : ℤ) * (m : ℤ) ^ (m * a) = (m : ℤ) ^ (a * m + 1) := by
      rw [mul_comm m a]
      exact (by rw [pow_succ, mul_comm] : (m : ℤ) ^ (a * m + 1) = _).symm
    have hZ : ((applyRM hm hm ops (trivial m m)).size : ℤ) = ((m ^ (a * m + 1) : ℕ) : ℤ) := by
      rw [← hev, hm_mul, add_sub_cancel_right, hma]; push_cast; rfl
    exact Int.ofNat.inj hZ
  exact ⟨hconj, hsz, by rw [← hconj, conjugate_size, hsz]⟩

/-- Example 6.3 (non-self-conjugacy): when `a ≥ 2` and `m ≥ 2`, `(M^a R^a)^(m - 1) M^a R (1)_m`
is not self-conjugate. -/
theorem example63_cmp_not_selfConj {m a : ℕ} (hm : 2 ≤ m) (ha : 2 ≤ a) :
    let μ := applyRM hm hm (repMR a a (m - 1) ++ List.replicate a .M ++ [.R]) (trivial m m)
    μ ≠ μ.conjugate := by
  dsimp only
  intro heq
  rw [(example63_cmp_size hm (a := a)).1] at heq
  have hseq := applyRM_trivial_inj hm hm heq
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  have htake := congrArg (List.take 2) hseq
  cases hmr : m - 1 with
  | zero => simp [hmr, List.replicate_succ] at htake
  | succ r => simp [hmr, repMR_succ, List.replicate_succ] at htake

/-- Example 6.3 (conjugate `(m^a, m)` and `(m, m^a)` partitions): `(M R^a)^(m - 1) M R (1)_{m^a}`
is a conjugate `(m^a, m)`-ary partition of `m ^ (a * m + 1)`, and `M R (M^a R)^(m - 1) (1)_m` is
its conjugate `(m, m^a)`-ary partition of `m ^ (a * m + 1)`. -/
theorem example63_conjugate_pair {m a : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) :
    let hma := two_le_pow_of_pos hm ha
    let μ₁ := applyRM hma hm (repMR 1 a (m - 1) ++ [.M, .R]) (trivial (m ^ a) m)
    let μ₂ := applyRM hm hma ([.M, .R] ++ repMR a 1 (m - 1)) (trivial m (m ^ a))
    μ₁.conjugate = μ₂ ∧ μ₁.size = m ^ (a * m + 1) ∧ μ₂.size = m ^ (a * m + 1) := by
  dsimp only
  set hma := two_le_pow_of_pos hm ha
  set ops₁ := repMR 1 a (m - 1) ++ [.M, .R]
  set ops₂ := [.M, .R] ++ repMR a 1 (m - 1)
  have hrev : ops₁.reverse.map RMOp.swap = ops₂ := by
    simp only [ops₁, ops₂, List.reverse_append, List.map_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, RMOp.swap_R, RMOp.swap_M,
      repMR_1_a_reverse_swap]
    rfl
  have hconj : (applyRM hma hm ops₁ (trivial (m ^ a) m)).conjugate =
      applyRM hm hma ops₂ (trivial m (m ^ a)) := by
    rw [conjugate_applyRM_trivial, hrev]
  have hdil : dilateOps a 1 ops₁ = repMR a a (m - 1) ++ List.replicate a .M ++ [.R] := by
    simp only [ops₁, dilateOps_append, dilateOps_repMR, mul_one, one_mul, dilateOps_cons_M,
      dilateOps_cons_R, dilateOps_nil, List.append_nil, List.replicate_one, List.append_assoc]
  have hsz1 : (applyRM hma hm ops₁ (trivial (m ^ a) m)).size = m ^ (a * m + 1) := by
    have hcast : ∀ {q₁ q₂ : ℕ} (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂), q₁ = q₂ →
        (applyRM hma hq₁ ops₁ (trivial (m ^ a) q₁)).size =
          (applyRM hma hq₂ ops₁ (trivial (m ^ a) q₂)).size := by
      intro q₁ q₂ hq₁ hq₂ heq; subst heq; rfl
    have hsz_eq := size_applyRM_dilateOps (m := m) (q := m) hm hm ha (le_refl 1) ops₁
    rw [hdil, (example63_cmp_size hm (a := a)).2.1] at hsz_eq
    rw [hcast hm (two_le_pow_of_pos hm (le_refl 1)) (pow_one m).symm]
    exact hsz_eq.symm
  exact ⟨hconj, hsz1, by rw [← hconj, conjugate_size, hsz1]⟩

end Example63

end Papers.arxiv_2609_08799.ConjAryPartition
