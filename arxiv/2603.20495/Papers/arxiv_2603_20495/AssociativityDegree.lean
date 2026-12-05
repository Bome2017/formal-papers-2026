module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Chapman, Ilan Levin, "Central Products
   of Cayley-Dickson Loops", arXiv:2603.20495, https://arxiv.org/abs/2603.20495v3, DOI:
   https://doi.org/10.46298/jonas.17802. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20495.Commutators

/-!
# Associativity Degree of Cayley–Dickson Loops

This module formalizes Section 4 (Associativity Degree, Theorem 4.1, and the `n = 2, 3` examples)
of Adam Chapman and Ilan Levin, *"Central Products of Cayley-Dickson Loops"*
(`arXiv:2603.20495v3`, *Journal of Non-Associative Structures* 1(1), 2026, `jonas18583.tex`),
building on di-associativity from `Diassociativity`:

1. **Associativity degree (`IsAssocTriple`, `groupOfIsAssocTriple`,
   `isAssocTriple_iff_associates_of_isMoufang`, `associativityDegree`, §4, L155)**:
   - `ℙ_𝒜(L)` is the probability that a uniformly random triple `(x, y, z) ∈ L^3` generates an
     associative subgroup `⟨x, y, z⟩` (carrying a `Group` structure via
     `Loop.IsSubloop.groupOfMulAssoc`).
   - In any Moufang loop, `IsAssocTriple (x, y, z)` is equivalent to `(x * y) * z = x * (y * z)`
     by Moufang's theorem (`isAssocTriple_iff_associates_of_isMoufang`, §4, L155).
2. **Theorem 4.1 (`associativityDegree_cayleyDicksonLoop`, `associativityDegree_standardCDLoop`,
   §4, L157–168)**:
   - For any `n`-fold Cayley–Dickson loop over a finite subgroup `Z ≤ Fˣ` with `char(F) ≠ 2` (and
     in particular `L_n = (-1, …, -1)_Z`),
     `ℙ_𝒜(L_n) = (7 · 4^n - 14 · 2^n + 8) / 8^n`.
   - Explicit evaluations for `n = 2` (`ℙ_𝒜(L_2) = 1`) and `n = 3` (`ℙ_𝒜(L_3) = 43 / 64`,
     `jonas18583.tex`, §4, L170), plus concrete non-vacuity witnesses (`Q_8` and `O_16`, §2, L47;
     §4, L170).
-/

public section

namespace Papers.arxiv_2603_20495

/-! ### 1. Associativity degree and Theorem 4.1 (`jonas18583.tex`, §4, L155–170) -/

/-- A triple `(x, y, z)` in a loop `L` generates an associative subgroup `⟨x, y, z⟩` when
multiplication on `Loop.subloopClosure {x, y, z}` is associative (`jonas18583.tex`, §4, L155). -/
def IsAssocTriple {L : Type*} [Loop L] (t : L × L × L) : Prop :=
  ∀ a ∈ Loop.subloopClosure ({t.1, t.2.1, t.2.2} : Set L),
    ∀ b ∈ Loop.subloopClosure ({t.1, t.2.1, t.2.2} : Set L),
      ∀ c ∈ Loop.subloopClosure ({t.1, t.2.1, t.2.2} : Set L),
        (a * b) * c = a * (b * c)

/-- When `IsAssocTriple t` holds, the generated subloop `⟨t.1, t.2.1, t.2.2⟩` carries a `Group`
structure via `Loop.IsSubloop.groupOfMulAssoc` (`jonas18583.tex`, §4, L155). -/
@[instance_reducible]
def groupOfIsAssocTriple {L : Type*} [Loop L] {t : L × L × L} (ht : IsAssocTriple t) :
    Group (Loop.subloopClosure ({t.1, t.2.1, t.2.2} : Set L)) :=
  Loop.IsSubloop.groupOfMulAssoc (Loop.isSubloop_subloopClosure _) fun _ _ _ ha hb hc ↦
    ht _ ha _ hb _ hc

/-- In any Moufang loop `L`, a triple `(x, y, z)` generates an associative subgroup `⟨x, y, z⟩`
if and only if `(x * y) * z = x * (y * z)`, by Moufang's theorem (`jonas18583.tex`, §4, L155). -/
theorem isAssocTriple_iff_associates_of_isMoufang {L : Type*} [Loop L]
    (hM : Loop.IsMoufang L) (t : L × L × L) :
    IsAssocTriple t ↔ (t.1 * t.2.1) * t.2.2 = t.1 * (t.2.1 * t.2.2) := by
  constructor
  · intro ht
    exact ht t.1 (Loop.subset_subloopClosure _ (by simp))
      t.2.1 (Loop.subset_subloopClosure _ (by simp))
      t.2.2 (Loop.subset_subloopClosure _ (by simp))
  · intro hassoc a ha b hb c hc
    have hsub := hM.isAssociative_subloopClosure ((Loop.associates_iff t.1 t.2.1 t.2.2).mpr hassoc)
    exact congrArg Subtype.val (hsub ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩)

/-- The associativity degree `ℙ_𝒜(L)` of a finite loop `L`, defined as the probability that a
uniformly random triple `(x, y, z) ∈ L × L × L` generates a group `⟨x, y, z⟩`
(`jonas18583.tex`, §4, L155). -/
noncomputable def associativityDegree (L : Type*) [Loop L] [Fintype L] : ℚ :=
  let _ : DecidablePred (IsAssocTriple (L := L)) := Classical.decPred _
  ((Finset.univ.filter (IsAssocTriple (L := L))).card : ℚ) /
    ((Fintype.card L : ℚ) ^ 3)

theorem associativityDegree_def (L : Type*) [Loop L] [Fintype L]
    [DecidablePred (IsAssocTriple (L := L))] :
    associativityDegree L =
      ((Finset.univ.filter (IsAssocTriple (L := L))).card : ℚ) /
        ((Fintype.card L : ℚ) ^ 3) := by
  unfold associativityDegree
  convert rfl

/-- The standard `n`-fold Cayley–Dickson loop `L_n = (-1, …, -1)_Z` (`jonas18583.tex`,
§4, L155). -/
abbrev standardCDLoop (F : Type*) [Field F] (n : ℕ) (Z : Subgroup Fˣ)
    (hneg : (-1 : Fˣ) ∈ Z) : Type _ :=
  CayleyDicksonLoop F n Z hneg (fun _ ↦ ⟨-1, hneg⟩)

section AssocDegreeProof

variable {F : Type*} [Field F] {n : ℕ} {Z : Subgroup Fˣ} {hneg : (-1 : Fˣ) ∈ Z}
  {γ : Fin n → Z}

private lemma negOne_mul_assoc_left (x y : CayleyDicksonLoop F n Z hneg γ) :
    (CayleyDicksonLoop.negOne * x) * y = CayleyDicksonLoop.negOne * (x * y) := by
  apply CayleyDicksonLoop.ext
  · simp only [CayleyDicksonLoop.mul_coeff, CayleyDicksonLoop.negOne_coeff,
      CayleyDicksonLoop.negOne_idx, CayleyDicksonLoop.mul_idx_val, Fin.val_zero, Nat.zero_xor,
      loopMulCoeff_zero_left hneg γ x.idx.isLt,
      loopMulCoeff_zero_left hneg γ (Nat.xor_lt_two_pow x.idx.isLt y.idx.isLt), mul_one]
    ac_rfl
  · exact Fin.ext (by simp [CayleyDicksonLoop.mul_idx_val])

private lemma negOne_mul_assoc_mid (x y : CayleyDicksonLoop F n Z hneg γ) :
    x * (CayleyDicksonLoop.negOne * y) = CayleyDicksonLoop.negOne * (x * y) := by
  apply CayleyDicksonLoop.ext
  · simp only [CayleyDicksonLoop.mul_coeff, CayleyDicksonLoop.negOne_coeff,
      CayleyDicksonLoop.negOne_idx, CayleyDicksonLoop.mul_idx_val, Fin.val_zero, Nat.zero_xor,
      loopMulCoeff_zero_left hneg γ y.idx.isLt,
      loopMulCoeff_zero_left hneg γ (Nat.xor_lt_two_pow x.idx.isLt y.idx.isLt), mul_one]
    ac_rfl
  · exact Fin.ext (by simp [CayleyDicksonLoop.mul_idx_val])

private lemma mul_anticomm_of_idx (x y : CayleyDicksonLoop F n Z hneg γ)
    (hx : x.idx ≠ 0) (hy : y.idx ≠ 0) (hxy : x.idx ≠ y.idx) :
    x * y = CayleyDicksonLoop.negOne * (y * x) := by
  have hanti : idxAnticomm x.idx y.idx = true :=
    idxAnticomm_eq_true_iff.mpr ⟨hx, hy, hxy⟩
  have hcomm := loopMulCoeff_comm_sign (F := F) (hneg := hneg) γ x.idx y.idx
  rw [hanti] at hcomm
  simp only [↓reduceIte] at hcomm
  apply CayleyDicksonLoop.ext
  · simp only [CayleyDicksonLoop.mul_coeff, CayleyDicksonLoop.negOne_coeff,
      CayleyDicksonLoop.negOne_idx, Fin.val_zero,
      loopMulCoeff_zero_left hneg γ (y * x).idx.isLt, mul_one, hcomm]
    ac_rfl
  · apply Fin.ext
    simp [CayleyDicksonLoop.mul_idx_val, Nat.xor_comm]

/-- Predicate on index triples `(u, v, w) : Fin (2 ^ n)^3` characterizing triples whose
`𝔽_2`-span has dimension `≤ 2` (`jonas18583.tex`, §4, proof of Theorem 4.1, L162). -/
def isAssocIdxTriple {n : ℕ} (u v w : Fin (2 ^ n)) : Prop :=
  u = 0 ∨ (v = 0 ∨ v = u) ∨ (w = 0 ∨ w = u ∨ w = v ∨ w.val = u.val ^^^ v.val)

instance instDecidableIsAssocIdxTriple {n : ℕ} (u v w : Fin (2 ^ n)) :
    Decidable (isAssocIdxTriple u v w) :=
  inferInstanceAs
    (Decidable (u = 0 ∨ (v = 0 ∨ v = u) ∨ (w = 0 ∨ w = u ∨ w = v ∨ w.val = u.val ^^^ v.val)))

private lemma subloopTwo_assoc (x y : CayleyDicksonLoop F n Z hneg γ)
    {a b c : CayleyDicksonLoop F n Z hneg γ}
    (ha : a.idx.val = 0 ∨ a.idx.val = x.idx.val ∨ a.idx.val = y.idx.val ∨
      a.idx.val = x.idx.val ^^^ y.idx.val)
    (hb : b.idx.val = 0 ∨ b.idx.val = x.idx.val ∨ b.idx.val = y.idx.val ∨
      b.idx.val = x.idx.val ^^^ y.idx.val)
    (hc : c.idx.val = 0 ∨ c.idx.val = x.idx.val ∨ c.idx.val = y.idx.val ∨
      c.idx.val = x.idx.val ^^^ y.idx.val) :
    IsAssocTriple (a, b, c) := by
  let S : Set (CayleyDicksonLoop F n Z hneg γ) :=
    {w | w.idx.val = 0 ∨ w.idx.val = x.idx.val ∨ w.idx.val = y.idx.val ∨
      w.idx.val = x.idx.val ^^^ y.idx.val}
  have hxor_closed : ∀ {u v : ℕ},
      (u = 0 ∨ u = x.idx.val ∨ u = y.idx.val ∨ u = x.idx.val ^^^ y.idx.val) →
      (v = 0 ∨ v = x.idx.val ∨ v = y.idx.val ∨ v = x.idx.val ^^^ y.idx.val) →
      (u ^^^ v = 0 ∨ u ^^^ v = x.idx.val ∨ u ^^^ v = y.idx.val ∨
        u ^^^ v = x.idx.val ^^^ y.idx.val) := by
    intro u v hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · left; exact Nat.xor_self 0
    · right; left; exact Nat.zero_xor _
    · right; right; left; exact Nat.zero_xor _
    · right; right; right; exact Nat.zero_xor _
    · right; left; exact Nat.xor_zero _
    · left; exact Nat.xor_self _
    · right; right; right; rfl
    · right; right; left; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · right; right; left; exact Nat.xor_zero _
    · right; right; right; exact Nat.xor_comm _ _
    · left; exact Nat.xor_self _
    · right; left; rw [Nat.xor_comm x.idx.val y.idx.val, ← Nat.xor_assoc, Nat.xor_self,
        Nat.zero_xor]
    · right; right; right; exact Nat.xor_zero _
    · right; right; left; rw [Nat.xor_comm x.idx.val y.idx.val, Nat.xor_assoc, Nat.xor_self,
        Nat.xor_zero]
    · right; left; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · left; exact Nat.xor_self _
  have hS : Loop.IsSubloop S :=
    ⟨Or.inl rfl,
      fun u v hu hv ↦ by
        change (u * v).idx.val = 0 ∨ _
        rw [CayleyDicksonLoop.mul_idx_val]
        exact hxor_closed hu hv,
      fun u v hu hv ↦ by
        change (Quasigroup.ldiv u v).idx.val = 0 ∨ _
        rw [CayleyDicksonLoop.ldiv_idx_val]
        exact hxor_closed hu hv,
      fun u v hu hv ↦ by
        change (Quasigroup.rdiv u v).idx.val = 0 ∨ _
        rw [CayleyDicksonLoop.rdiv_idx_val]
        exact hxor_closed hu hv⟩
  have hsub : Loop.subloopClosure ({a, b, c} : Set (CayleyDicksonLoop F n Z hneg γ)) ⊆ S :=
    Loop.subloopClosure_minimal hS fun w hw ↦ by
      rcases hw with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
  intro p hp q hq r hr
  apply CayleyDicksonLoop.ext
  · simp only [CayleyDicksonLoop.mul_coeff, CayleyDicksonLoop.mul_idx_val]
    have hassoc := loopMulCoeff_assoc_of_two_gen hneg γ x.idx y.idx p.idx q.idx r.idx
      (hsub hp) (hsub hq) (hsub hr)
    calc
      p.coeff * q.coeff * loopMulCoeff hneg γ p.idx.val q.idx.val * r.coeff *
          loopMulCoeff hneg γ (p.idx.val ^^^ q.idx.val) r.idx.val
        = p.coeff * q.coeff * r.coeff *
            (loopMulCoeff hneg γ p.idx.val q.idx.val *
              loopMulCoeff hneg γ (p.idx.val ^^^ q.idx.val) r.idx.val) := by ac_rfl
      _ = p.coeff * q.coeff * r.coeff *
            (loopMulCoeff hneg γ q.idx.val r.idx.val *
              loopMulCoeff hneg γ p.idx.val (q.idx.val ^^^ r.idx.val)) := by rw [hassoc]
      _ = p.coeff * (q.coeff * r.coeff * loopMulCoeff hneg γ q.idx.val r.idx.val) *
            loopMulCoeff hneg γ p.idx.val (q.idx.val ^^^ r.idx.val) := by ac_rfl
  · exact Fin.ext (Nat.xor_assoc p.idx.val q.idx.val r.idx.val)

/-- A triple `(a, b, c)` in `CayleyDicksonLoop F n Z hneg γ` (with `char(F) ≠ 2`) generates an
associative subgroup if and only if its basis indices lie in a `≤ 2`-dimensional `𝔽_2`-subspace
(`jonas18583.tex`, §4, proof of Theorem 4.1, L162). -/
theorem isAssocTriple_cayleyDicksonLoop_iff (h2 : (2 : F) ≠ 0)
    (a b c : CayleyDicksonLoop F n Z hneg γ) :
    IsAssocTriple (a, b, c) ↔ isAssocIdxTriple a.idx b.idx c.idx := by
  constructor
  · intro hassoc
    by_contra hnot
    unfold isAssocIdxTriple at hnot
    push Not at hnot
    rcases hnot with ⟨ha0, ⟨hb0, hba⟩, hc0, hca, hcb, hcab⟩
    have hab0 : (a * b).idx ≠ 0 := by
      intro h
      have hval : a.idx.val ^^^ b.idx.val = 0 := congrArg Fin.val h
      have heq : a.idx.val = b.idx.val := by
        have := congrArg (fun k ↦ k ^^^ b.idx.val) hval
        simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using this
      exact hba (Fin.ext heq.symm)
    have habc : (a * b).idx ≠ c.idx := fun h ↦ hcab (congrArg Fin.val h).symm
    have hS_a : a ∈ Loop.subloopClosure ({a, b, c} : Set _) :=
      Loop.subset_subloopClosure _ (by simp)
    have hS_b : b ∈ Loop.subloopClosure ({a, b, c} : Set _) :=
      Loop.subset_subloopClosure _ (by simp)
    have hS_c : c ∈ Loop.subloopClosure ({a, b, c} : Set _) :=
      Loop.subset_subloopClosure _ (by simp)
    have hbc : b * c = CayleyDicksonLoop.negOne * (c * b) :=
      mul_anticomm_of_idx b c hb0 hc0 (Ne.symm hcb)
    have hac : a * c = CayleyDicksonLoop.negOne * (c * a) :=
      mul_anticomm_of_idx a c ha0 hc0 (Ne.symm hca)
    have hab_c : (a * b) * c = CayleyDicksonLoop.negOne * (c * (a * b)) :=
      mul_anticomm_of_idx (a * b) c hab0 hc0 habc
    have hcomm : (a * b) * c = c * (a * b) := by
      calc
        (a * b) * c = a * (b * c) := hassoc a hS_a b hS_b c hS_c
        _ = a * (CayleyDicksonLoop.negOne * (c * b)) := by rw [hbc]
        _ = CayleyDicksonLoop.negOne * (a * (c * b)) := negOne_mul_assoc_mid a (c * b)
        _ = CayleyDicksonLoop.negOne * ((a * c) * b) := by rw [← hassoc a hS_a c hS_c b hS_b]
        _ = CayleyDicksonLoop.negOne * ((CayleyDicksonLoop.negOne * (c * a)) * b) := by rw [hac]
        _ = CayleyDicksonLoop.negOne * (CayleyDicksonLoop.negOne * ((c * a) * b)) := by
              rw [negOne_mul_assoc_left (c * a) b]
        _ = (CayleyDicksonLoop.negOne * CayleyDicksonLoop.negOne) * ((c * a) * b) :=
              (negOne_mul_assoc_left CayleyDicksonLoop.negOne ((c * a) * b)).symm
        _ = (c * a) * b := by rw [CayleyDicksonLoop.negOne_mul_negOne, one_mul]
        _ = c * (a * b) := hassoc c hS_c a hS_a b hS_b
    have hneg_eq : CayleyDicksonLoop.negOne * (c * (a * b)) = 1 * (c * (a * b)) := by
      rw [one_mul, ← hab_c, hcomm]
    exact CayleyDicksonLoop.negOne_ne_one h2 (Quasigroup.mul_right_cancel hneg_eq)
  · intro hidx
    rcases hidx with ha0 | (hb0 | hba) | (hc0 | hca | hcb | hcab)
    · exact subloopTwo_assoc b c (Or.inl (congrArg Fin.val ha0))
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
    · exact subloopTwo_assoc a c (Or.inr (Or.inl rfl))
        (Or.inl (congrArg Fin.val hb0)) (Or.inr (Or.inr (Or.inl rfl)))
    · exact subloopTwo_assoc a c (Or.inr (Or.inl rfl))
        (Or.inr (Or.inl (congrArg Fin.val hba))) (Or.inr (Or.inr (Or.inl rfl)))
    · exact subloopTwo_assoc a b (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inl (congrArg Fin.val hc0))
    · exact subloopTwo_assoc a b (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl (congrArg Fin.val hca)))
    · exact subloopTwo_assoc a b (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl (congrArg Fin.val hcb))))
    · exact subloopTwo_assoc a b (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr hcab)))

private lemma card_assocIdxTriple_eq (n : ℕ) :
    ((Finset.univ.filter fun p : Fin (2 ^ n) × Fin (2 ^ n) × Fin (2 ^ n) ↦
        isAssocIdxTriple p.1 p.2.1 p.2.2).card : ℚ) =
      7 * (4 : ℚ) ^ n - 14 * (2 : ℚ) ^ n + 8 := by
  have hsum :
      (Finset.univ.filter fun p : Fin (2 ^ n) × Fin (2 ^ n) × Fin (2 ^ n) ↦
          isAssocIdxTriple p.1 p.2.1 p.2.2).card =
        ∑ u : Fin (2 ^ n), ∑ v : Fin (2 ^ n),
          (Finset.univ.filter fun w : Fin (2 ^ n) ↦ isAssocIdxTriple u v w).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hall : (Finset.univ.filter fun p : Fin (2 ^ 0) × Fin (2 ^ 0) × Fin (2 ^ 0) ↦
        isAssocIdxTriple p.1 p.2.1 p.2.2) = Finset.univ := by
      ext ⟨u, v, w⟩
      have hu0 : u = 0 := Fin.ext (by omega)
      simp [isAssocIdxTriple, hu0]
    rw [hall, Finset.card_univ]
    norm_num
  · have h2n_ge : 2 ≤ 2 ^ n := by
      calc
        2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn_pos
    have hu_inner : ∀ u : Fin (2 ^ n),
        (∑ v : Fin (2 ^ n),
            (Finset.univ.filter fun w : Fin (2 ^ n) ↦ isAssocIdxTriple u v w).card) =
          if u = 0 then 2 ^ n * 2 ^ n else 2 * 2 ^ n + (2 ^ n - 2) * 4 := by
      intro u
      by_cases hu0 : u = 0
      · subst hu0
        simp only [↓reduceIte]
        have hall : ∀ v : Fin (2 ^ n),
            (Finset.univ.filter fun w : Fin (2 ^ n) ↦ isAssocIdxTriple (0 : Fin (2 ^ n)) v w) =
              Finset.univ := fun v ↦ by
          ext w
          simp [isAssocIdxTriple]
        simp [hall]
      · simp only [hu0, ↓reduceIte]
        have hv_inner : ∀ v : Fin (2 ^ n),
            (Finset.univ.filter fun w : Fin (2 ^ n) ↦ isAssocIdxTriple u v w).card =
              if v = 0 ∨ v = u then 2 ^ n else 4 := by
          intro v
          by_cases hv : v = 0 ∨ v = u
          · simp only [hv, ↓reduceIte]
            have hall : (Finset.univ.filter fun w : Fin (2 ^ n) ↦ isAssocIdxTriple u v w) =
                Finset.univ := by
              ext w
              simp [isAssocIdxTriple, hv]
            simp [hall]
          · simp only [hv, ↓reduceIte]
            push Not at hv
            rcases hv with ⟨hv0, hvu⟩
            let uv : Fin (2 ^ n) := ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow u.isLt v.isLt⟩
            have huv0 : uv ≠ 0 := by
              intro h
              have hval : u.val ^^^ v.val = 0 := congrArg Fin.val h
              have heq : u.val = v.val := by
                have := congrArg (fun k ↦ k ^^^ v.val) hval
                simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using this
              exact hvu (Fin.ext heq.symm)
            have huvu : uv ≠ u := by
              intro h
              have hval : u.val ^^^ v.val = u.val := congrArg Fin.val h
              have heq : v.val = 0 := by
                have := congrArg (fun k ↦ u.val ^^^ k) hval
                simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
              exact hv0 (Fin.ext heq)
            have huvv : uv ≠ v := by
              intro h
              have hval : u.val ^^^ v.val = v.val := congrArg Fin.val h
              have heq : u.val = 0 := by
                have := congrArg (fun k ↦ k ^^^ v.val) hval
                simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
              exact hu0 (Fin.ext heq)
            have hset : (Finset.univ.filter fun w : Fin (2 ^ n) ↦ isAssocIdxTriple u v w) =
                {0, u, v, uv} := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, isAssocIdxTriple, hu0,
                hv0, hvu, false_or, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl | rfl | h)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
              · rintro (rfl | rfl | rfl | rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
            rw [hset]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Ne.symm huvv]
            · simp [Ne.symm hvu, Ne.symm huvu]
            · simp [Ne.symm hu0, Ne.symm hv0, Ne.symm huv0]
        have hcongr : (∑ v : Fin (2 ^ n),
            (Finset.univ.filter fun w : Fin (2 ^ n) ↦ isAssocIdxTriple u v w).card) =
            ∑ v : Fin (2 ^ n), if v = 0 ∨ v = u then 2 ^ n else 4 :=
          Finset.sum_congr rfl fun v _ ↦ hv_inner v
        rw [hcongr, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        have hpair : (Finset.univ.filter fun v : Fin (2 ^ n) ↦ v = 0 ∨ v = u) = {0, u} := by
          ext v; simp
        have hcard_pair : (Finset.univ.filter fun v : Fin (2 ^ n) ↦ v = 0 ∨ v = u).card = 2 := by
          rw [hpair, Finset.card_pair (Ne.symm hu0)]
        have hcard_compl :
            (Finset.univ.filter fun v : Fin (2 ^ n) ↦ ¬ (v = 0 ∨ v = u)).card = 2 ^ n - 2 := by
          have hcomp := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (2 ^ n))))
            (p := fun v : Fin (2 ^ n) ↦ v = 0 ∨ v = u)
          rw [hcard_pair, Finset.card_univ, Fintype.card_fin] at hcomp
          omega
        rw [hcard_pair, hcard_compl]
    have htotal_nat :
        (Finset.univ.filter fun p : Fin (2 ^ n) × Fin (2 ^ n) × Fin (2 ^ n) ↦
            isAssocIdxTriple p.1 p.2.1 p.2.2).card =
          2 ^ n * 2 ^ n + (2 ^ n - 1) * (2 * 2 ^ n + (2 ^ n - 2) * 4) := by
      rw [hsum]
      have hcongr :
          (∑ u : Fin (2 ^ n), ∑ v : Fin (2 ^ n),
              (Finset.univ.filter fun w : Fin (2 ^ n) ↦ isAssocIdxTriple u v w).card) =
            ∑ u : Fin (2 ^ n), if u = 0 then 2 ^ n * 2 ^ n else 2 * 2 ^ n + (2 ^ n - 2) * 4 :=
        Finset.sum_congr rfl fun u _ ↦ hu_inner u
      rw [hcongr, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hzero : (Finset.univ.filter fun u : Fin (2 ^ n) ↦ u = 0) = {0} := by
        ext u; simp
      have hcard_zero : (Finset.univ.filter fun u : Fin (2 ^ n) ↦ u = 0).card = 1 := by
        rw [hzero, Finset.card_singleton]
      have hcard_nz : (Finset.univ.filter fun u : Fin (2 ^ n) ↦ ¬ u = 0).card = 2 ^ n - 1 := by
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 ^ n))))
          (p := fun u : Fin (2 ^ n) ↦ u = 0)
        rw [hcard_zero, Finset.card_univ, Fintype.card_fin] at hcomp
        omega
      rw [hcard_zero, hcard_nz, one_mul]
    rw [htotal_nat]
    have h1le : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1le, Nat.cast_sub h2n_ge]
    have h4 : (4 : ℚ) ^ n = (2 : ℚ) ^ n * (2 : ℚ) ^ n := by
      rw [← mul_pow]
      norm_num
    rw [h4]
    ring

/-- General form of **Theorem 4.1** (`jonas18583.tex`, §4, L157–159): for any `n`-fold
Cayley–Dickson loop `(γ_1, …, γ_n)_Z` over a finite subgroup `Z ≤ Fˣ` (`char(F) ≠ 2`),
`ℙ_𝒜((γ_1, …, γ_n)_Z) = (7 · 4^n - 14 · 2^n + 8) / 8^n`. -/
theorem associativityDegree_cayleyDicksonLoop [Fintype Z] (h2 : (2 : F) ≠ 0) :
    associativityDegree (CayleyDicksonLoop F n Z hneg γ) =
      (7 * (4 : ℚ) ^ n - 14 * (2 : ℚ) ^ n + 8) / (8 : ℚ) ^ n := by
  classical
  have : Nonempty Z := ⟨1⟩
  rw [associativityDegree_def, CayleyDicksonLoop.card_eq]
  let e : CayleyDicksonLoop F n Z hneg γ × CayleyDicksonLoop F n Z hneg γ ×
      CayleyDicksonLoop F n Z hneg γ ≃
      (Z × Z × Z) × (Fin (2 ^ n) × Fin (2 ^ n) × Fin (2 ^ n)) :=
    { toFun := fun p ↦ ((p.1.coeff, p.2.1.coeff, p.2.2.coeff), (p.1.idx, p.2.1.idx, p.2.2.idx))
      invFun := fun q ↦ (⟨q.1.1, q.2.1⟩, ⟨q.1.2.1, q.2.2.1⟩, ⟨q.1.2.2, q.2.2.2⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
  have hcard :
      (Finset.univ.filter (IsAssocTriple (L := CayleyDicksonLoop F n Z hneg γ))).card =
        (Fintype.card Z) ^ 3 *
          (Finset.univ.filter fun p : Fin (2 ^ n) × Fin (2 ^ n) × Fin (2 ^ n) ↦
            isAssocIdxTriple p.1 p.2.1 p.2.2).card := by
    have hbij :
        (Finset.univ.filter (IsAssocTriple (L := CayleyDicksonLoop F n Z hneg γ))).card =
          ((Finset.univ : Finset (Z × Z × Z)) ×ˢ
            (Finset.univ.filter fun p : Fin (2 ^ n) × Fin (2 ^ n) × Fin (2 ^ n) ↦
              isAssocIdxTriple p.1 p.2.1 p.2.2)).card := by
      refine Finset.card_bij (fun p _ ↦ e p) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_product, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
        exact (isAssocTriple_cayleyDicksonLoop_iff h2 p.1 p.2.1 p.2.2).mp hp.2
      · intro p₁ _ p₂ _ h
        exact e.injective h
      · intro q hq
        rw [Finset.mem_product, Finset.mem_filter] at hq
        refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _,
          (isAssocTriple_cayleyDicksonLoop_iff h2 (e.symm q).1 (e.symm q).2.1
            (e.symm q).2.2).mpr hq.2.2⟩
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
    ring
  rw [hcard]
  push_cast
  rw [card_assocIdxTriple_eq]
  have hZ_ne : (Fintype.card Z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h8 : ((2 : ℚ) ^ n) ^ 3 = (8 : ℚ) ^ n := by
    rw [← pow_mul, mul_comm n 3, pow_mul]
    norm_num
  rw [mul_pow, h8]
  field_simp

/-- **Theorem 4.1** (`jonas18583.tex`, §4, L157–159):
The associativity degree of the `n`-fold Cayley–Dickson loop `L_n = (-1, …, -1)_Z` (over a finite
subgroup `Z ≤ Fˣ` with `char(F) ≠ 2`) is
`ℙ_𝒜(L_n) = (7 · 4^n - 14 · 2^n + 8) / 8^n`. -/
theorem associativityDegree_standardCDLoop [Fintype Z] (h2 : (2 : F) ≠ 0) :
    associativityDegree (standardCDLoop F n Z hneg) =
      (7 * (4 : ℚ) ^ n - 14 * (2 : ℚ) ^ n + 8) / (8 : ℚ) ^ n :=
  associativityDegree_cayleyDicksonLoop h2

/-- Example `n = 2` (`jonas18583.tex`, §4, L170): `ℙ_𝒜(L_2) = 64 / 64 = 1`. -/
theorem associativityDegree_standardCDLoop_two [Fintype Z] (h2 : (2 : F) ≠ 0) :
    associativityDegree (standardCDLoop F 2 Z hneg) = 1 := by
  rw [associativityDegree_standardCDLoop h2]
  norm_num

/-- Example `n = 3` (`jonas18583.tex`, §4, L170): `ℙ_𝒜(L_3) = 344 / 512 = 43 / 64`. -/
theorem associativityDegree_standardCDLoop_three [Fintype Z] (h2 : (2 : F) ≠ 0) :
    associativityDegree (standardCDLoop F 3 Z hneg) = 43 / 64 := by
  rw [associativityDegree_standardCDLoop h2]
  norm_num

end AssocDegreeProof

/-! ### 2. Concrete Non-Vacuity Witnesses (`Q_8` and `O_16`) -/

/-- Non-vacuity witness for `Q_8 = (-1, -1)_{±1}` (`jonas18583.tex`, §2, L47; §4, L170):
order `8` and associativity degree `1`. -/
theorem nonvacuity_quaternionLoop :
    Fintype.card (standardCDLoop ℚ 2 signSubgroupRat neg_one_mem_signSubgroupRat) = 8 ∧
      associativityDegree (standardCDLoop ℚ 2 signSubgroupRat neg_one_mem_signSubgroupRat) = 1 := by
  have hcardZ : Fintype.card signSubgroupRat = 2 := by
    rw [Fintype.card_congr signSubgroupRatEquivBool, Fintype.card_bool]
  refine ⟨?_, associativityDegree_standardCDLoop_two (by norm_num : (2 : ℚ) ≠ 0)⟩
  rw [CayleyDicksonLoop.card_eq, hcardZ]
  norm_num

/-- Non-vacuity witness for `O_16 = (-1, -1, -1)_{±1}` (`jonas18583.tex`, §2, L47; §4, L170):
order `16` and associativity degree `43 / 64`. -/
theorem nonvacuity_octonionLoop :
    Fintype.card (standardCDLoop ℚ 3 signSubgroupRat neg_one_mem_signSubgroupRat) = 16 ∧
      associativityDegree
        (standardCDLoop ℚ 3 signSubgroupRat neg_one_mem_signSubgroupRat) = 43 / 64 := by
  have hcardZ : Fintype.card signSubgroupRat = 2 := by
    rw [Fintype.card_congr signSubgroupRatEquivBool, Fintype.card_bool]
  refine ⟨?_, associativityDegree_standardCDLoop_three (by norm_num : (2 : ℚ) ≠ 0)⟩
  rw [CayleyDicksonLoop.card_eq, hcardZ]
  norm_num

end Papers.arxiv_2603_20495
