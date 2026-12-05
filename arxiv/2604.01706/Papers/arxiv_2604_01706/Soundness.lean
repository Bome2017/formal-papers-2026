module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Yu. Shaprynskii, "Semiring
   identities in the semigroup $B_2$", arXiv:2604.01706, https://arxiv.org/abs/2604.01706.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01706.Defs
public import Papers.arxiv_2604_01706.EdgeClosure

/-!
# Soundness and Necessity of the $B_2$-Invariants via Quotient Separation Valuations

This module establishes the evaluation theory of constant-free additively idempotent semiring
polynomials in the $5$-element Brandt semiring `B2Semiring` ($B_2$) and proves the necessity
direction of the edge-closure characterization of identities in $B_2$, under standard Lean axioms.

1. **Word-product and polynomial evaluation rules in `B2Semiring`**: criteria for
   `FreeSemigroup.lift v w = 0` and exact `b2Unit` formulas for nonzero word products, together with
   additive collapse of polynomials having a zero word or two distinct nonzero word values.
2. **Quotient separation valuations $\mathrm{val}_\varphi$**: given `φ : RhoQuotient q → Fin 2`,
   the letter assignment `valPhi q φ` evaluates every word `w ∈ q.wordSupport` and the polynomial
   `q` itself to `b2Unit (φ (initQuot q)) (φ (termQuot q))`.
3. **Characterization of nonzero evaluations and reversal duality**: a polynomial evaluation
   `p.realize v` in `B2Semiring` is nonzero if and only if `v` agrees on `content p` with
   `valPhi p φ` for some `φ : RhoQuotient p → Fin 2`, yielding a direct semantic proof of
   sufficiency of `SameB2Invariants` as well as multiplicative-opposite transpose duality
   `b2MulOppositeEquiv` via `star`.
4. **Necessity of the four $B_2$-invariants**: proofs that `SatisfiesEquation B2Semiring p q`
   forces `content p = content q`, `rho p = rho q`, `initClass p = initClass q`, and (dually)
   `termClass p = termClass q`, combined into `sameB2Invariants_of_satisfiesEquation_b2`.

## Main declarations

- `Papers.arxiv_2604_01706.lift_b2_eq_zero_of_exists_mem_toList_eq_zero`,
  `Papers.arxiv_2604_01706.lift_b2_eq_zero_of_hasAdjPair_mul_eq_zero`,
  `Papers.arxiv_2604_01706.lift_b2_eq_b2Unit_of_hasAdjPair`,
  `Papers.arxiv_2604_01706.lift_b2_eq_b2Unit_of_forall_index`,
  `Papers.arxiv_2604_01706.lift_b2_ne_zero_iff`: word evaluation criteria in `B2Semiring`.
- `Papers.arxiv_2604_01706.realize_eq_zero_of_exists_wordSupport_zero`,
  `Papers.arxiv_2604_01706.realize_eq_zero_of_exists_wordSupport_ne`,
  `Papers.arxiv_2604_01706.realize_b2_ne_zero_iff`: polynomial zero/nonzero criteria in
  `B2Semiring`.
- `Papers.arxiv_2604_01706.valPhi`, `Papers.arxiv_2604_01706.valPhi_of_mem_content`,
  `Papers.arxiv_2604_01706.valPhi_of_notMem_content`, `Papers.arxiv_2604_01706.b2Row_valPhi`,
  `Papers.arxiv_2604_01706.b2Col_valPhi`,
  `Papers.arxiv_2604_01706.lift_valPhi_of_mem_wordSupport`,
  `Papers.arxiv_2604_01706.realize_valPhi_self`: quotient separation valuations.
- `Papers.arxiv_2604_01706.realize_b2_ne_zero_iff_exists_valPhi`,
  `Papers.arxiv_2604_01706.rhoQuotEquiv`, `Papers.arxiv_2604_01706.b2MulOppositeEquiv`,
  `Papers.arxiv_2604_01706.satisfiesEquation_b2_reverse_iff`: nonzero valuation
  characterization, invariant quotient transport, and transpose reversal duality.
- `Papers.arxiv_2604_01706.content_subset_of_satisfiesEquation_b2`,
  `Papers.arxiv_2604_01706.content_eq_of_satisfiesEquation_b2`,
  `Papers.arxiv_2604_01706.rho_eq_of_satisfiesEquation_b2`,
  `Papers.arxiv_2604_01706.initClass_eq_of_satisfiesEquation_b2`,
  `Papers.arxiv_2604_01706.termClass_eq_of_satisfiesEquation_b2`,
  `Papers.arxiv_2604_01706.sameB2Invariants_of_satisfiesEquation_b2`: necessity of the four
  $B_2$-invariants.

## Source correspondence

- Source file: `B2-id.tex` (`arXiv:2604.01706`).
- Section 2, lines 173–185: word-product and
  polynomial zero/nonzero evaluation rules in `B2Semiring`.
- Section 2, lines 217–230 (Eq. `\label{phi}`): `valPhi`, `lift_valPhi_of_mem_wordSupport`,
  `realize_valPhi_self`.
- Section 2, lines 206–248 (Lemma `\label{equivalence}`, "only if" part of Theorem
  `\label{main2}`): `content_subset_of_satisfiesEquation_b2`, `content_eq_of_satisfiesEquation_b2`,
  `rho_eq_of_satisfiesEquation_b2`, `initClass_eq_of_satisfiesEquation_b2`,
  `termClass_eq_of_satisfiesEquation_b2`, `sameB2Invariants_of_satisfiesEquation_b2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_01706

open FirstOrder FirstOrder.Language

/-! ### 1. Word-Product and Polynomial Evaluation Rules in $B_2$ -/

section B2Evaluation

/-- Congruence for `b2Row` across equal nonzero elements of `B2Semiring`. -/
theorem b2Row_eq_of_eq {a b : B2Semiring} (ha : a ≠ 0) (hb : b ≠ 0) (h : a = b) :
    b2Row a ha = b2Row b hb := by subst h; rfl

/-- Congruence for `b2Col` across equal nonzero elements of `B2Semiring`. -/
theorem b2Col_eq_of_eq {a b : B2Semiring} (ha : a ≠ 0) (hb : b ≠ 0) (h : a = b) :
    b2Col a ha = b2Col b hb := by subst h; rfl

/-- Product of two nonzero elements in `B2Semiring` vanishes when the left column index differs
from the right row index. -/
theorem b2_mul_eq_zero_of_col_ne_row {x y : B2Semiring} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : b2Col x hx ≠ b2Row y hy) : x * y = 0 :=
  not_not.mp fun hxy ↦ h (b2_mul_ne_zero_iff.mp hxy).2.2

/-- If a word `w` contains a letter `z` with `v z = 0`, then `FreeSemigroup.lift v w = 0` in
`B2Semiring`. -/
theorem lift_b2_eq_zero_of_exists_mem_toList_eq_zero {α : Type*} {v : α → B2Semiring}
    {w : FreeSemigroup α} (h : ∃ z ∈ w.toList, v z = 0) : FreeSemigroup.lift v w = 0 := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    rcases h with ⟨z, hz, hvz⟩
    rw [FreeSemigroup.toList_of, List.mem_singleton] at hz
    simpa [hz] using hvz
  | ih2 a u _ ih =>
    rcases h with ⟨z, hz, hvz⟩
    rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.singleton_append,
      List.mem_cons] at hz
    rw [map_mul, FreeSemigroup.lift_of]
    rcases hz with rfl | hzu
    · rw [hvz, zero_mul]
    · rw [ih ⟨z, hzu, hvz⟩, mul_zero]

private lemma freeSemigroup_eq_of_or_of_mul {α : Type*} (w : FreeSemigroup α) :
    w = FreeSemigroup.of w.head ∨ ∃ t : FreeSemigroup α, w = FreeSemigroup.of w.head * t := by
  cases w with
  | mk h l =>
    cases l with
    | nil => exact Or.inl rfl
    | cons b t => exact Or.inr ⟨⟨b, t⟩, rfl⟩

/-- If an adjacent letter pair `(x, y)` in `w` satisfies `v x * v y = 0`, then
`FreeSemigroup.lift v w = 0` in `B2Semiring`. -/
theorem lift_b2_eq_zero_of_hasAdjPair_mul_eq_zero {α : Type*} {v : α → B2Semiring}
    {w : FreeSemigroup α} {x y : α} (hadj : HasAdjPair w x y) (hxy : v x * v y = 0) :
    FreeSemigroup.lift v w = 0 := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => exact False.elim (not_hasAdjPair_of a x y hadj)
  | ih2 a u _ ih =>
    rw [hasAdjPair_mul_iff] at hadj
    rcases hadj with ha | hu | ⟨hlast, rfl⟩
    · exact False.elim (not_hasAdjPair_of a x y ha)
    · rw [map_mul, ih hu, mul_zero]
    · rw [FreeSemigroup.last_of] at hlast
      subst hlast
      rcases freeSemigroup_eq_of_or_of_mul u with hu | ⟨t, ht⟩
      · rw [hu, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, hxy]
      · rw [ht, map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, ← mul_assoc,
          hxy, zero_mul]

/-- If an adjacent letter pair `(x, y)` in `w` maps to nonzero elements whose inner indices
differ (`b2Col (v x) hx ≠ b2Row (v y) hy`), then `FreeSemigroup.lift v w = 0` in `B2Semiring`. -/
theorem lift_b2_eq_zero_of_hasAdjPair_col_ne_row {α : Type*} {v : α → B2Semiring}
    {w : FreeSemigroup α} {x y : α} (hadj : HasAdjPair w x y) (hx : v x ≠ 0) (hy : v y ≠ 0)
    (hne : b2Col (v x) hx ≠ b2Row (v y) hy) : FreeSemigroup.lift v w = 0 :=
  lift_b2_eq_zero_of_hasAdjPair_mul_eq_zero hadj (b2_mul_eq_zero_of_col_ne_row hx hy hne)

/-- The first letter `w.head` belongs to `w.toList`. -/
theorem head_mem_toList {α : Type*} (w : FreeSemigroup α) : w.head ∈ w.toList := by
  rw [FreeSemigroup.toList_def]; exact List.mem_cons_self

/-- The last letter `w.last` belongs to `w.toList`. -/
theorem last_mem_toList {α : Type*} (w : FreeSemigroup α) : w.last ∈ w.toList := by
  rw [FreeSemigroup.last_def]; exact List.getLast_mem w.toList_ne_nil

/-- If every letter of `w` maps to a nonzero element of `B2Semiring` and every adjacent pair
`(x, y)` in `w` satisfies `b2Col (v x) _ = b2Row (v y) _`, then `FreeSemigroup.lift v w` equals
`b2Unit (b2Row (v w.head) _) (b2Col (v w.last) _)`. -/
theorem lift_b2_eq_b2Unit_of_hasAdjPair {α : Type*} {v : α → B2Semiring} {w : FreeSemigroup α}
    (hnz : ∀ z ∈ w.toList, v z ≠ 0)
    (hadj : ∀ x y : α, HasAdjPair w x y →
      ∀ (hx : v x ≠ 0) (hy : v y ≠ 0), b2Col (v x) hx = b2Row (v y) hy) :
    FreeSemigroup.lift v w =
      b2Unit (b2Row (v w.head) (hnz w.head (head_mem_toList w)))
        (b2Col (v w.last) (hnz w.last (last_mem_toList w))) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    rw [FreeSemigroup.lift_of]
    exact (b2Unit_b2Row_b2Col (hnz a (head_mem_toList (FreeSemigroup.of a)))).symm
  | ih2 a u _ ih =>
    have hnz_u : ∀ z ∈ u.toList, v z ≠ 0 := fun z hz ↦
      hnz z (by rw [FreeSemigroup.toList_mul, List.mem_append]; exact Or.inr hz)
    have hadj_u : ∀ x y : α, HasAdjPair u x y →
        ∀ (hx : v x ≠ 0) (hy : v y ≠ 0), b2Col (v x) hx = b2Row (v y) hy :=
      fun x y hxy ↦
        hadj x y ((hasAdjPair_mul_iff (FreeSemigroup.of a) u x y).mpr (Or.inr (Or.inl hxy)))
    have ha_nz : v a ≠ 0 := hnz a (head_mem_toList (FreeSemigroup.of a * u))
    have hu_head_nz : v u.head ≠ 0 := hnz_u u.head (head_mem_toList u)
    have hu_last_nz : v u.last ≠ 0 := hnz_u u.last (last_mem_toList u)
    have hboundary : HasAdjPair (FreeSemigroup.of a * u) a u.head :=
      (hasAdjPair_mul_iff (FreeSemigroup.of a) u a u.head).mpr
        (Or.inr (Or.inr ⟨FreeSemigroup.last_of a, rfl⟩))
    have hcol_row : b2Col (v a) ha_nz = b2Row (v u.head) hu_head_nz :=
      hadj a u.head hboundary ha_nz hu_head_nz
    rw [map_mul, FreeSemigroup.lift_of, ih hnz_u hadj_u, ← b2Unit_b2Row_b2Col ha_nz, hcol_row,
      b2Unit_mul_b2Unit_same]
    rfl

/-- Index-based form of `lift_b2_eq_b2Unit_of_hasAdjPair`: if every letter in `w.toList` is nonzero
and `b2Col (v w.toList[i]) _ = b2Row (v w.toList[i + 1]) _` for all `i + 1 < w.toList.length`,
then `FreeSemigroup.lift v w = b2Unit (b2Row (v w.head) _) (b2Col (v w.last) _)`. -/
theorem lift_b2_eq_b2Unit_of_forall_index {α : Type*} {v : α → B2Semiring} {w : FreeSemigroup α}
    (hnz : ∀ z ∈ w.toList, v z ≠ 0)
    (hidx : ∀ (i : ℕ) (hi : i + 1 < w.toList.length),
      b2Col (v (w.toList[i]'(Nat.lt_of_succ_lt hi))) (hnz _ (List.getElem_mem _)) =
      b2Row (v (w.toList[i + 1]'hi)) (hnz _ (List.getElem_mem _))) :
    FreeSemigroup.lift v w =
      b2Unit (b2Row (v w.head) (hnz w.head (head_mem_toList w)))
        (b2Col (v w.last) (hnz w.last (last_mem_toList w))) := by
  refine lift_b2_eq_b2Unit_of_hasAdjPair hnz fun x y hadj hx hy ↦ ?_
  obtain ⟨i, hi, rfl, rfl⟩ := (hasAdjPair_iff_exists_index w x y).mp hadj
  exact hidx i hi

/-- Characterization of `FreeSemigroup.lift v w ≠ 0` in `B2Semiring`: every letter in `w` maps
to a nonzero element and every adjacent pair matches column index to row index. -/
theorem lift_b2_ne_zero_iff {α : Type*} {v : α → B2Semiring} {w : FreeSemigroup α} :
    FreeSemigroup.lift v w ≠ 0 ↔
      (∀ z ∈ w.toList, v z ≠ 0) ∧
        (∀ x y : α, HasAdjPair w x y →
          ∀ (hx : v x ≠ 0) (hy : v y ≠ 0), b2Col (v x) hx = b2Row (v y) hy) := by
  refine ⟨fun hw ↦ ⟨fun z hz hvz ↦ hw (lift_b2_eq_zero_of_exists_mem_toList_eq_zero ⟨z, hz, hvz⟩),
    fun x y hadj hx hy ↦ by
      by_contra hne
      exact hw (lift_b2_eq_zero_of_hasAdjPair_col_ne_row hadj hx hy hne)⟩,
    fun ⟨hnz, hadj⟩ ↦ ?_⟩
  rw [lift_b2_eq_b2Unit_of_hasAdjPair hnz hadj]
  exact b2Unit_ne_zero _ _

/-- Row index of a nonzero word evaluation `FreeSemigroup.lift v w` in `B2Semiring` equals the
row index of `v w.head`. -/
theorem b2Row_lift_of_ne_zero {α : Type*} {v : α → B2Semiring} {w : FreeSemigroup α}
    (hw : FreeSemigroup.lift v w ≠ 0) :
    ∃ hwhead : v w.head ≠ 0,
      b2Row (FreeSemigroup.lift v w) hw = b2Row (v w.head) hwhead := by
  obtain ⟨hnz, hadj⟩ := lift_b2_ne_zero_iff.mp hw
  have hwhead : v w.head ≠ 0 := hnz w.head (head_mem_toList w)
  refine ⟨hwhead, ?_⟩
  exact (b2Row_eq_of_eq hw (b2Unit_ne_zero _ _)
    (lift_b2_eq_b2Unit_of_hasAdjPair hnz hadj)).trans (b2Row_b2Unit _ _)

/-- Column index of a nonzero word evaluation `FreeSemigroup.lift v w` in `B2Semiring` equals the
column index of `v w.last`. -/
theorem b2Col_lift_of_ne_zero {α : Type*} {v : α → B2Semiring} {w : FreeSemigroup α}
    (hw : FreeSemigroup.lift v w ≠ 0) :
    ∃ hwlast : v w.last ≠ 0,
      b2Col (FreeSemigroup.lift v w) hw = b2Col (v w.last) hwlast := by
  obtain ⟨hnz, hadj⟩ := lift_b2_ne_zero_iff.mp hw
  have hwlast : v w.last ≠ 0 := hnz w.last (last_mem_toList w)
  refine ⟨hwlast, ?_⟩
  exact (b2Col_eq_of_eq hw (b2Unit_ne_zero _ _)
    (lift_b2_eq_b2Unit_of_hasAdjPair hnz hadj)).trans (b2Col_b2Unit _ _)

/-- A nonempty `finsetSum` in an `AddIdempSemiring` whose summands all equal `c` equals `c`. -/
theorem finsetSum_const {S ι : Type*} [AddIdempSemiring S] {s : Finset ι} (hs : s.Nonempty)
    (f : ι → S) (c : S) (hf : ∀ a ∈ s, f a = c) : AddIdempSemiring.finsetSum s hs f = c := by
  refine AddIdempSemiring.natLE_antisymm
    ((AddIdempSemiring.finsetSum_natLE_iff hs f).mpr fun a ha ↦
      (hf a ha) ▸ AddIdempSemiring.natLE_refl c) ?_
  let ⟨a, ha⟩ := hs
  exact (hf a ha) ▸ AddIdempSemiring.natLE_finsetSum hs f ha

/-- If some word in `p.wordSupport` evaluates to `0` under `v : α → B2Semiring`, then
`p.realize v = 0`. -/
theorem realize_eq_zero_of_exists_wordSupport_zero {α : Type*} [DecidableEq α]
    {p : addIdempSemiring.Term α} {v : α → B2Semiring}
    (h : ∃ w ∈ p.wordSupport, FreeSemigroup.lift v w = 0) : p.realize v = 0 := by
  rcases h with ⟨w, hw, hlift⟩
  have hle : AddIdempSemiring.natLE (FreeSemigroup.lift v w) (p.realize v) := by
    rw [AddIdempSemiring.realize_eq_finsetSum_wordSupport]
    exact AddIdempSemiring.natLE_finsetSum p.wordSupport_nonempty (FreeSemigroup.lift v) hw
  rw [hlift, AddIdempSemiring.natLE_iff, b2_zero_add] at hle
  exact hle.symm

/-- If two words in `p.wordSupport` take distinct values under `FreeSemigroup.lift v` in
`B2Semiring`, then `p.realize v = 0`. -/
theorem realize_eq_zero_of_exists_wordSupport_ne {α : Type*} [DecidableEq α]
    {p : addIdempSemiring.Term α} {v : α → B2Semiring} {w₁ w₂ : FreeSemigroup α}
    (hw₁ : w₁ ∈ p.wordSupport) (hw₂ : w₂ ∈ p.wordSupport)
    (hne : FreeSemigroup.lift v w₁ ≠ FreeSemigroup.lift v w₂) : p.realize v = 0 := by
  by_contra hp
  have heq : ∀ w ∈ p.wordSupport, FreeSemigroup.lift v w = p.realize v := fun w hw ↦ by
    have hle : AddIdempSemiring.natLE (FreeSemigroup.lift v w) (p.realize v) := by
      rw [AddIdempSemiring.realize_eq_finsetSum_wordSupport]
      exact AddIdempSemiring.natLE_finsetSum p.wordSupport_nonempty (FreeSemigroup.lift v) hw
    rw [AddIdempSemiring.natLE_iff] at hle
    exact AddIdempSemiring.eq_of_add_ne_flatZero (by rw [flatZero_brandt, hle]; exact hp)
  exact hne ((heq w₁ hw₁).trans (heq w₂ hw₂).symm)

/-- A polynomial `p` evaluates to a nonzero element in `B2Semiring` under `v` if and only if
every word in `p.wordSupport` evaluates to the same nonzero element `c`. -/
theorem realize_b2_ne_zero_iff {α : Type*} [DecidableEq α]
    {p : addIdempSemiring.Term α} {v : α → B2Semiring} :
    p.realize v ≠ 0 ↔
      ∃ c : B2Semiring, c ≠ 0 ∧ ∀ w ∈ p.wordSupport, FreeSemigroup.lift v w = c := by
  constructor
  · intro hp
    refine ⟨p.realize v, hp, fun w hw ↦ ?_⟩
    have hle : AddIdempSemiring.natLE (FreeSemigroup.lift v w) (p.realize v) := by
      rw [AddIdempSemiring.realize_eq_finsetSum_wordSupport]
      exact AddIdempSemiring.natLE_finsetSum p.wordSupport_nonempty (FreeSemigroup.lift v) hw
    rw [AddIdempSemiring.natLE_iff] at hle
    exact AddIdempSemiring.eq_of_add_ne_flatZero (by rw [flatZero_brandt, hle]; exact hp)
  · rintro ⟨c, hcnz, hconst⟩
    rw [AddIdempSemiring.realize_eq_finsetSum_wordSupport,
      finsetSum_const p.wordSupport_nonempty (FreeSemigroup.lift v) c hconst]
    exact hcnz

end B2Evaluation

/-! ### 2. Quotient Separation Valuations $\mathrm{val}_\varphi$ -/

section ValPhi

/-- Quotient separation valuation $\mathrm{val}_\varphi \colon \alpha \to B_2$ associated with
a polynomial `q` and a map `φ : RhoQuotient q → Fin 2`: sends each letter `z ∈ content q` to
$e_{\varphi((z,1)\rho(\mathbf{q})),\, \varphi((z,2)\rho(\mathbf{q}))}$ and all letters outside
`content q` to `0`. -/
@[expose] def valPhi {α : Type*} [DecidableEq α] (q : addIdempSemiring.Term α)
    (φ : RhoQuotient q → Fin 2) (z : α) : B2Semiring :=
  if hz : z ∈ content q then
    b2Unit (φ (rhoQuotMk q (⟨z, hz⟩, .one))) (φ (rhoQuotMk q (⟨z, hz⟩, .two)))
  else 0

/-- Definitional unfolding of `valPhi`. -/
theorem valPhi_def {α : Type*} [DecidableEq α] (q : addIdempSemiring.Term α)
    (φ : RhoQuotient q → Fin 2) (z : α) :
    valPhi q φ z =
      if hz : z ∈ content q then
        b2Unit (φ (rhoQuotMk q (⟨z, hz⟩, .one))) (φ (rhoQuotMk q (⟨z, hz⟩, .two)))
      else 0 := rfl

/-- Evaluation of `valPhi q φ` on a letter `z ∈ content q`. -/
@[simp] theorem valPhi_of_mem_content {α : Type*} [DecidableEq α]
    (q : addIdempSemiring.Term α) (φ : RhoQuotient q → Fin 2) {z : α} (hz : z ∈ content q) :
    valPhi q φ z =
      b2Unit (φ (rhoQuotMk q (⟨z, hz⟩, .one))) (φ (rhoQuotMk q (⟨z, hz⟩, .two))) := by
  simp only [valPhi_def, hz, ↓reduceDIte]

/-- Evaluation of `valPhi q φ` on a letter `z ∉ content q`. -/
@[simp] theorem valPhi_of_notMem_content {α : Type*} [DecidableEq α]
    (q : addIdempSemiring.Term α) (φ : RhoQuotient q → Fin 2) {z : α} (hz : z ∉ content q) :
    valPhi q φ z = 0 := by
  simp only [valPhi_def, hz, ↓reduceDIte]

/-- For every `z ∈ content q`, `valPhi q φ z ≠ 0`. -/
theorem valPhi_ne_zero_of_mem_content {α : Type*} [DecidableEq α]
    (q : addIdempSemiring.Term α) (φ : RhoQuotient q → Fin 2) {z : α} (hz : z ∈ content q) :
    valPhi q φ z ≠ 0 := by
  rw [valPhi_of_mem_content q φ hz]; exact b2Unit_ne_zero _ _

/-- If `valPhi q φ z ≠ 0`, then `z ∈ content q`. -/
theorem mem_content_of_valPhi_ne_zero {α : Type*} [DecidableEq α]
    {q : addIdempSemiring.Term α} {φ : RhoQuotient q → Fin 2} {z : α} (h : valPhi q φ z ≠ 0) :
    z ∈ content q := by
  by_contra hnc
  exact h (valPhi_of_notMem_content q φ hnc)

/-- Row index of `valPhi q φ z` for `z ∈ content q`. -/
theorem b2Row_valPhi {α : Type*} [DecidableEq α] (q : addIdempSemiring.Term α)
    (φ : RhoQuotient q → Fin 2) {z : α} (hz : z ∈ content q)
    (h : valPhi q φ z ≠ 0 := valPhi_ne_zero_of_mem_content q φ hz) :
    b2Row (valPhi q φ z) h = φ (rhoQuotMk q (⟨z, hz⟩, .one)) :=
  (b2Row_eq_of_eq h (b2Unit_ne_zero _ _) (valPhi_of_mem_content q φ hz)).trans (b2Row_b2Unit _ _)

/-- Column index of `valPhi q φ z` for `z ∈ content q`. -/
theorem b2Col_valPhi {α : Type*} [DecidableEq α] (q : addIdempSemiring.Term α)
    (φ : RhoQuotient q → Fin 2) {z : α} (hz : z ∈ content q)
    (h : valPhi q φ z ≠ 0 := valPhi_ne_zero_of_mem_content q φ hz) :
    b2Col (valPhi q φ z) h = φ (rhoQuotMk q (⟨z, hz⟩, .two)) :=
  (b2Col_eq_of_eq h (b2Unit_ne_zero _ _) (valPhi_of_mem_content q φ hz)).trans (b2Col_b2Unit _ _)

/-- Under the constant map `fun _ ↦ 0`, `valPhi q (fun _ ↦ 0)` sends `content q` to `e11` and
letters outside `content q` to `0`. -/
theorem valPhi_const_zero_eq {α : Type*} [DecidableEq α] (q : addIdempSemiring.Term α) (z : α) :
    valPhi q (fun _ ↦ 0) z = if z ∈ content q then e11 else 0 := by
  by_cases hz : z ∈ content q
  · rw [valPhi_of_mem_content q _ hz]; simp [hz]; rfl
  · rw [valPhi_of_notMem_content q _ hz]; simp [hz]

/-- Every word `w ∈ q.wordSupport` evaluates under `valPhi q φ` to
$e_{\varphi(\mathrm{Init}(\mathbf{q})),\, \varphi(\mathrm{Term}(\mathbf{q}))}$. -/
theorem lift_valPhi_of_mem_wordSupport {α : Type*} [DecidableEq α]
    (q : addIdempSemiring.Term α) (φ : RhoQuotient q → Fin 2) {w : FreeSemigroup α}
    (hw : w ∈ q.wordSupport) :
    FreeSemigroup.lift (valPhi q φ) w = b2Unit (φ (initQuot q)) (φ (termQuot q)) := by
  have hnz : ∀ z ∈ w.toList, valPhi q φ z ≠ 0 := fun z hz ↦
    valPhi_ne_zero_of_mem_content q φ (mem_content_iff_exists_wordSupport.mpr ⟨w, hw, hz⟩)
  have hadj : ∀ x y : α, HasAdjPair w x y →
      ∀ (hx : valPhi q φ x ≠ 0) (hy : valPhi q φ y ≠ 0),
        b2Col (valPhi q φ x) hx = b2Row (valPhi q φ y) hy := by
    intro x y hxy hx hy
    have hxc : x ∈ content q :=
      mem_content_iff_exists_wordSupport.mpr ⟨w, hw, hxy.mem_toList_left⟩
    have hyc : y ∈ content q :=
      mem_content_iff_exists_wordSupport.mpr ⟨w, hw, hxy.mem_toList_right⟩
    rw [b2Col_valPhi q φ hxc hx, b2Row_valPhi q φ hyc hy]
    exact congrArg φ (rhoQuotMk_eq_iff.mpr (rho_of_rho3 ⟨rfl, rfl, w, hw, hxy⟩))
  have hhead_c : w.head ∈ content q := head_mem_content_of_mem_wordSupport hw
  have hlast_c : w.last ∈ content q := last_mem_content_of_mem_wordSupport hw
  rw [lift_b2_eq_b2Unit_of_hasAdjPair hnz hadj,
    b2Row_valPhi q φ hhead_c (hnz w.head (head_mem_toList w)),
    b2Col_valPhi q φ hlast_c (hnz w.last (last_mem_toList w)),
    rhoQuotMk_head_one hw, rhoQuotMk_last_two hw]

/-- Evaluating `q` itself under `valPhi q φ` yields
$e_{\varphi(\mathrm{Init}(\mathbf{q})),\, \varphi(\mathrm{Term}(\mathbf{q}))}$. -/
theorem realize_valPhi_self {α : Type*} [DecidableEq α] (q : addIdempSemiring.Term α)
    (φ : RhoQuotient q → Fin 2) :
    q.realize (valPhi q φ) = b2Unit (φ (initQuot q)) (φ (termQuot q)) := by
  rw [AddIdempSemiring.realize_eq_finsetSum_wordSupport]
  exact finsetSum_const q.wordSupport_nonempty (FreeSemigroup.lift (valPhi q φ))
    (b2Unit (φ (initQuot q)) (φ (termQuot q)))
    fun w hw ↦ lift_valPhi_of_mem_wordSupport q φ hw

/-- For every `φ : RhoQuotient q → Fin 2`, `q.realize (valPhi q φ) ≠ 0`. -/
theorem realize_valPhi_self_ne_zero {α : Type*} [DecidableEq α] (q : addIdempSemiring.Term α)
    (φ : RhoQuotient q → Fin 2) : q.realize (valPhi q φ) ≠ 0 := by
  rw [realize_valPhi_self]; exact b2Unit_ne_zero _ _

end ValPhi

/-! ### 3. Nonzero Evaluation Characterization, Quotient Transport, and Reversal Duality -/

section CharacterizationAndDuality

/-- Two assignments agreeing on `content p` realize `p` to the same element in `B2Semiring`. -/
theorem realize_eq_of_eqOn_content {α : Type*} [DecidableEq α]
    (p : addIdempSemiring.Term α) {v₁ v₂ : α → B2Semiring}
    (h : ∀ z ∈ content p, v₁ z = v₂ z) : p.realize v₁ = p.realize v₂ := by
  induction p using AddIdempSemiring.term_ind with
  | var a => exact h a (by simp)
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [AddIdempSemiring.realize_addTerm]
    rw [ih₁ fun z hz ↦ h z (by rw [content_addTerm]; exact Finset.mem_union_left _ hz),
      ih₂ fun z hz ↦ h z (by rw [content_addTerm]; exact Finset.mem_union_right _ hz)]
  | mul p₁ p₂ ih₁ ih₂ =>
    simp only [AddIdempSemiring.realize_mulTerm]
    rw [ih₁ fun z hz ↦ h z (by rw [content_mulTerm]; exact Finset.mem_union_left _ hz),
      ih₂ fun z hz ↦ h z (by rw [content_mulTerm]; exact Finset.mem_union_right _ hz)]

/-- Semantic characterization of nonzero evaluations in `B2Semiring`: `p.realize v ≠ 0` if and
only if there exists `φ : RhoQuotient p → Fin 2` such that `v` agrees with `valPhi p φ` on
`content p`. -/
theorem realize_b2_ne_zero_iff_exists_valPhi {α : Type*} [DecidableEq α]
    {p : addIdempSemiring.Term α} {v : α → B2Semiring} :
    p.realize v ≠ 0 ↔ ∃ φ : RhoQuotient p → Fin 2, ∀ z ∈ content p, v z = valPhi p φ z := by
  constructor
  · intro hp
    obtain ⟨c, hcnz, hconst⟩ := realize_b2_ne_zero_iff.mp hp
    have hnz : ∀ z ∈ content p, v z ≠ 0 := fun z hz ↦ by
      obtain ⟨w, hw, hzw⟩ := mem_content_iff_exists_wordSupport.mp hz
      have hwnz : FreeSemigroup.lift v w ≠ 0 := (hconst w hw).symm ▸ hcnz
      exact (lift_b2_ne_zero_iff.mp hwnz).1 z hzw
    let f : {x : α // x ∈ content p} × EndTag → Fin 2 := fun a ↦
      match a.2 with
      | .one => b2Row (v a.1.1) (hnz a.1.1 a.1.2)
      | .two => b2Col (v a.1.1) (hnz a.1.1 a.1.2)
    have hf_gen : ∀ a b : {x : α // x ∈ content p} × EndTag,
        rhoGen p (a.1.1, a.2) (b.1.1, b.2) → f a = f b := by
      rintro ⟨⟨x, hx⟩, i⟩ ⟨⟨y, hy⟩, j⟩ (h1 | h2 | h3)
      · rcases h1 with ⟨rfl, rfl, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, rfl⟩⟩
        have hl1 : FreeSemigroup.lift v w₁ ≠ 0 := (hconst w₁ hw₁).symm ▸ hcnz
        have hl2 : FreeSemigroup.lift v w₂ ≠ 0 := (hconst w₂ hw₂).symm ▸ hcnz
        obtain ⟨h1', hr1⟩ := b2Row_lift_of_ne_zero hl1
        obtain ⟨h2', hr2⟩ := b2Row_lift_of_ne_zero hl2
        have hrc : b2Row (FreeSemigroup.lift v w₁) hl1 = b2Row (FreeSemigroup.lift v w₂) hl2 :=
          b2Row_eq_of_eq hl1 hl2 ((hconst w₁ hw₁).trans (hconst w₂ hw₂).symm)
        exact hr1.symm.trans (hrc.trans hr2)
      · rcases h2 with ⟨rfl, rfl, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, rfl⟩⟩
        have hl1 : FreeSemigroup.lift v w₁ ≠ 0 := (hconst w₁ hw₁).symm ▸ hcnz
        have hl2 : FreeSemigroup.lift v w₂ ≠ 0 := (hconst w₂ hw₂).symm ▸ hcnz
        obtain ⟨h1', hc1⟩ := b2Col_lift_of_ne_zero hl1
        obtain ⟨h2', hc2⟩ := b2Col_lift_of_ne_zero hl2
        have hcc : b2Col (FreeSemigroup.lift v w₁) hl1 = b2Col (FreeSemigroup.lift v w₂) hl2 :=
          b2Col_eq_of_eq hl1 hl2 ((hconst w₁ hw₁).trans (hconst w₂ hw₂).symm)
        exact hc1.symm.trans (hcc.trans hc2)
      · rcases h3 with ⟨rfl, rfl, w, hw, hadj⟩
        have hl : FreeSemigroup.lift v w ≠ 0 := (hconst w hw).symm ▸ hcnz
        exact (lift_b2_ne_zero_iff.mp hl).2 x y hadj (hnz x hx) (hnz y hy)
    have hf_eqv : ∀ a b : {x : α // x ∈ content p} × EndTag,
        Relation.EqvGen (fun x y : {x : α // x ∈ content p} × EndTag ↦
          rhoGen p (x.1.1, x.2) (y.1.1, y.2)) a b → f a = f b := by
      intro a b heqv
      induction heqv with
      | rel _ _ hxy => exact hf_gen _ _ hxy
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hf_rel : ∀ a b : {x : α // x ∈ content p} × EndTag, rhoSetoid p a b → f a = f b :=
      fun a b hab ↦ hf_eqv a b ((rhoSetoid_iff_eqvGen_subtype p a b).mp hab)
    let φ : RhoQuotient p → Fin 2 := Quotient.lift f hf_rel
    refine ⟨φ, fun z hz ↦ ?_⟩
    rw [valPhi_of_mem_content p φ hz]
    change v z = b2Unit (f (⟨z, hz⟩, .one)) (f (⟨z, hz⟩, .two))
    exact (b2Unit_b2Row_b2Col (hnz z hz)).symm
  · rintro ⟨φ, hφ⟩
    rw [realize_eq_of_eqOn_content p hφ]
    exact realize_valPhi_self_ne_zero p φ

/-- Canonical bijection `RhoQuotient p ≃ RhoQuotient q` induced by equal contents and edge-closure
relations (`content p = content q` and `rho p = rho q`). -/
@[expose] def rhoQuotEquiv {α : Type*} [DecidableEq α] {p q : addIdempSemiring.Term α}
    (hc : content p = content q) (hrho : rho p = rho q) : RhoQuotient p ≃ RhoQuotient q where
  toFun := Quotient.lift (fun a ↦ rhoQuotMk q (⟨a.1.1, hc ▸ a.1.2⟩, a.2)) fun a b hab ↦
    rhoQuotMk_eq_iff.mpr (by rw [← hrho]; exact (rhoSetoid_rel p a b).mp hab)
  invFun := Quotient.lift (fun b ↦ rhoQuotMk p (⟨b.1.1, hc.symm ▸ b.1.2⟩, b.2)) fun a b hab ↦
    rhoQuotMk_eq_iff.mpr (by rw [hrho]; exact (rhoSetoid_rel q a b).mp hab)
  left_inv c := by
    obtain ⟨a, rfl⟩ := rhoQuotMk_surjective p c
    rw [rhoQuotMk_def]
    exact rhoQuotMk_eq_iff.mpr (rho_refl_of_mem_content a.1.2)
  right_inv c := by
    obtain ⟨b, rfl⟩ := rhoQuotMk_surjective q c
    rw [rhoQuotMk_def]
    exact rhoQuotMk_eq_iff.mpr (rho_refl_of_mem_content b.1.2)

/-- Forward action of `rhoQuotEquiv` on quotient representatives. -/
theorem rhoQuotEquiv_mk {α : Type*} [DecidableEq α] {p q : addIdempSemiring.Term α}
    (hc : content p = content q) (hrho : rho p = rho q)
    {x : α} (hx : x ∈ content p) (i : EndTag) :
    rhoQuotEquiv hc hrho (rhoQuotMk p (⟨x, hx⟩, i)) = rhoQuotMk q (⟨x, hc ▸ hx⟩, i) := by
  rw [rhoQuotEquiv, Equiv.coe_fn_mk, rhoQuotMk_def]; rfl

/-- Inverse action of `rhoQuotEquiv` on quotient representatives. -/
theorem rhoQuotEquiv_symm_mk {α : Type*} [DecidableEq α] {p q : addIdempSemiring.Term α}
    (hc : content p = content q) (hrho : rho p = rho q)
    {x : α} (hx : x ∈ content q) (i : EndTag) :
    (rhoQuotEquiv hc hrho).symm (rhoQuotMk q (⟨x, hx⟩, i)) =
      rhoQuotMk p (⟨x, hc.symm ▸ hx⟩, i) := by
  rw [rhoQuotEquiv, Equiv.coe_fn_symm_mk, rhoQuotMk_def]; rfl

/-- Transporting `φ : RhoQuotient q → Fin 2` along `rhoQuotEquiv hc hrho` leaves `valPhi`
unchanged. -/
theorem valPhi_comp_rhoQuotEquiv {α : Type*} [DecidableEq α] {p q : addIdempSemiring.Term α}
    (hc : content p = content q) (hrho : rho p = rho q) (φ : RhoQuotient q → Fin 2) :
    valPhi p (φ ∘ rhoQuotEquiv hc hrho) = valPhi q φ := by
  funext z
  by_cases hz : z ∈ content p
  · have hzq : z ∈ content q := hc ▸ hz
    rw [valPhi_of_mem_content p _ hz, valPhi_of_mem_content q _ hzq]
    simp only [Function.comp_apply, rhoQuotEquiv_mk]
  · have hzq : z ∉ content q := hc ▸ hz
    rw [valPhi_of_notMem_content p _ hz, valPhi_of_notMem_content q _ hzq]

/-- Under `content p = content q` and `rho p = rho q`, `rhoQuotEquiv` maps `initQuot p` to
`initQuot q` if and only if `initClass p = initClass q`. -/
theorem rhoQuotEquiv_initQuot_eq_iff {α : Type*} [DecidableEq α] {p q : addIdempSemiring.Term α}
    (hc : content p = content q) (hrho : rho p = rho q) :
    rhoQuotEquiv hc hrho (initQuot p) = initQuot q ↔ initClass p = initClass q := by
  obtain ⟨w, hw⟩ := p.wordSupport_nonempty
  have hwc : w.head ∈ content p := head_mem_content_of_mem_wordSupport hw
  rw [← rhoQuotMk_head_one hw hwc, rhoQuotEquiv_mk, rhoQuotMk_eq_initQuot_iff]
  constructor
  · intro hmem
    obtain ⟨w', hw'⟩ := q.wordSupport_nonempty
    rw [initClass_eq_rhoClass_of_mem_wordSupport hw, initClass_eq_rhoClass_of_mem_wordSupport hw']
    have hrq : rho q (w'.head, .one) (w.head, .one) :=
      (mem_initClass_iff_of_mem_wordSupport hw').mp hmem
    ext u
    rw [mem_rhoClass_iff, mem_rhoClass_iff]
    exact ⟨fun hu ↦ rho_trans hrq (hrho ▸ hu), fun hu ↦ hrho ▸ rho_trans (rho_symm hrq) hu⟩
  · intro heq
    rw [← heq]
    exact head_one_mem_initClass_of_mem_wordSupport hw

/-- Under `content p = content q` and `rho p = rho q`, `rhoQuotEquiv` maps `termQuot p` to
`termQuot q` if and only if `termClass p = termClass q`. -/
theorem rhoQuotEquiv_termQuot_eq_iff {α : Type*} [DecidableEq α] {p q : addIdempSemiring.Term α}
    (hc : content p = content q) (hrho : rho p = rho q) :
    rhoQuotEquiv hc hrho (termQuot p) = termQuot q ↔ termClass p = termClass q := by
  obtain ⟨w, hw⟩ := p.wordSupport_nonempty
  have hwc : w.last ∈ content p := last_mem_content_of_mem_wordSupport hw
  rw [← rhoQuotMk_last_two hw hwc, rhoQuotEquiv_mk, rhoQuotMk_eq_termQuot_iff]
  constructor
  · intro hmem
    obtain ⟨w', hw'⟩ := q.wordSupport_nonempty
    rw [termClass_eq_rhoClass_of_mem_wordSupport hw, termClass_eq_rhoClass_of_mem_wordSupport hw']
    have hrq : rho q (w'.last, .two) (w.last, .two) :=
      (mem_termClass_iff_of_mem_wordSupport hw').mp hmem
    ext u
    rw [mem_rhoClass_iff, mem_rhoClass_iff]
    exact ⟨fun hu ↦ rho_trans hrq (hrho ▸ hu), fun hu ↦ hrho ▸ rho_trans (rho_symm hrq) hu⟩
  · intro heq
    rw [← heq]
    exact last_two_mem_termClass_of_mem_wordSupport hw

/-- Direct semantic proof that matching $B_2$-invariants imply equational satisfaction in
`B2Semiring`. -/
theorem satisfiesEquation_b2_of_sameB2Invariants_semantic {α : Type*} [DecidableEq α]
    {p q : addIdempSemiring.Term α} (h : SameB2Invariants p q) :
    SatisfiesEquation B2Semiring p q := by
  have himp : ∀ {a b : addIdempSemiring.Term α}, SameB2Invariants a b →
      ∀ v : α → B2Semiring, a.realize v ≠ 0 → a.realize v = b.realize v := by
    intro a b hab v ha
    rcases (sameB2Invariants_iff a b).mp hab with ⟨hac, harho, hainit, haterm⟩
    obtain ⟨φ, hφ⟩ := realize_b2_ne_zero_iff_exists_valPhi.mp ha
    let ψ : RhoQuotient b → Fin 2 := φ ∘ (rhoQuotEquiv hac harho).symm
    have hψ : ∀ z ∈ content b, v z = valPhi b ψ z := fun z hz ↦ by
      have hza : z ∈ content a := hac.symm ▸ hz
      rw [hφ z hza, valPhi_of_mem_content a φ hza, valPhi_of_mem_content b ψ hz]
      dsimp only [ψ]
      simp only [Function.comp_apply, rhoQuotEquiv_symm_mk]
    have hinit_q : (rhoQuotEquiv hac harho).symm (initQuot b) = initQuot a :=
      (rhoQuotEquiv hac harho).symm_apply_eq.mpr
        ((rhoQuotEquiv_initQuot_eq_iff hac harho).mpr hainit).symm
    have hterm_q : (rhoQuotEquiv hac harho).symm (termQuot b) = termQuot a :=
      (rhoQuotEquiv hac harho).symm_apply_eq.mpr
        ((rhoQuotEquiv_termQuot_eq_iff hac harho).mpr haterm).symm
    rw [realize_eq_of_eqOn_content a hφ, realize_eq_of_eqOn_content b hψ,
      realize_valPhi_self, realize_valPhi_self]
    change b2Unit (φ (initQuot a)) (φ (termQuot a)) =
      b2Unit (φ ((rhoQuotEquiv hac harho).symm (initQuot b)))
        (φ ((rhoQuotEquiv hac harho).symm (termQuot b)))
    rw [hinit_q, hterm_q]
  intro v
  by_cases hp : p.realize v = 0
  · by_cases hq : q.realize v = 0
    · exact hp.trans hq.symm
    · exact (himp (sameB2Invariants_symm h) v hq).symm
  · exact himp h v hp

private lemma b2_star_add (a b : B2Semiring) : star (a + b) = star a + star b := by
  rw [b2_add_eq, b2_add_eq]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (congrArg star h1))
  · exact False.elim (h1 (star_injective h2))
  · simp

/-- Canonical `addIdempSemiring`-isomorphism `B2Semiringᵐᵒᵖ ≃[addIdempSemiring] B2Semiring` given
by matrix transposition (`star`). -/
@[expose] def b2MulOppositeEquiv : B2Semiringᵐᵒᵖ ≃[addIdempSemiring] B2Semiring where
  toFun x := star x.unop
  invFun y := MulOpposite.op (star y)
  left_inv x := by simp
  right_inv y := by simp
  map_fun' f xs := by
    cases f
    · exact b2_star_add (xs 0).unop (xs 1).unop
    · exact star_mul (xs 1).unop (xs 0).unop
  map_rel' r _ := r.elim

/-- Forward evaluation of `b2MulOppositeEquiv`. -/
@[simp] theorem b2MulOppositeEquiv_apply (x : B2Semiringᵐᵒᵖ) :
    b2MulOppositeEquiv x = star x.unop := rfl

/-- Inverse evaluation of `b2MulOppositeEquiv`. -/
@[simp] theorem b2MulOppositeEquiv_symm_apply (y : B2Semiring) :
    b2MulOppositeEquiv.symm y = MulOpposite.op (star y) := rfl

/-- Equational satisfaction in `B2Semiring` is invariant under simultaneous syntactic reversal of
terms (transpose duality). -/
theorem satisfiesEquation_b2_reverse_iff {α : Type*} (p q : addIdempSemiring.Term α) :
    SatisfiesEquation B2Semiring p.reverse q.reverse ↔ SatisfiesEquation B2Semiring p q :=
  (AddIdempSemiring.satisfiesEquation_mulOpposite_iff p q).symm.trans
    b2MulOppositeEquiv.satisfiesEquation_iff

end CharacterizationAndDuality

/-! ### 4. Necessity of the Four $B_2$-Invariants -/

section Necessity

/-- Separating binary map on `RhoQuotient q` sending a target class `c₀` to `0` and all other
classes to `1`. -/
private def sepMap {α : Type*} [DecidableEq α] (q : addIdempSemiring.Term α) (c₀ : RhoQuotient q) :
    RhoQuotient q → Fin 2 := fun c ↦ if c = c₀ then 0 else 1

private lemma sepMap_self {α : Type*} [DecidableEq α] (q : addIdempSemiring.Term α)
    (c₀ : RhoQuotient q) : sepMap q c₀ c₀ = 0 := by simp [sepMap]

private lemma sepMap_ne {α : Type*} [DecidableEq α] (q : addIdempSemiring.Term α)
    {c₀ c : RhoQuotient q} (h : c ≠ c₀) : sepMap q c₀ c = 1 := by simp [sepMap, h]

private lemma sepMap_self_ne {α : Type*} [DecidableEq α] (q : addIdempSemiring.Term α)
    {c₀ c : RhoQuotient q} (h : c ≠ c₀) : sepMap q c₀ c₀ ≠ sepMap q c₀ c := by
  rw [sepMap_self, sepMap_ne q h]; decide

/-- Step 1 of necessity (inclusion): if `B2Semiring` satisfies `p ≈ q`, then
$c(\mathbf{p}) \subseteq c(\mathbf{q})$. -/
theorem content_subset_of_satisfiesEquation_b2 {α : Type*} [DecidableEq α]
    {p q : addIdempSemiring.Term α} (hsat : SatisfiesEquation B2Semiring p q) :
    content p ⊆ content q := by
  intro x hxp
  by_contra hxq
  let v : α → B2Semiring := valPhi q (fun _ ↦ 0)
  have hvq : q.realize v = b2Unit 0 0 := realize_valPhi_self q (fun _ ↦ 0)
  obtain ⟨w, hw, hxw⟩ := mem_content_iff_exists_wordSupport.mp hxp
  have hvx : v x = 0 := valPhi_of_notMem_content q _ hxq
  have hvp : p.realize v = 0 :=
    realize_eq_zero_of_exists_wordSupport_zero
      ⟨w, hw, lift_b2_eq_zero_of_exists_mem_toList_eq_zero ⟨x, hxw, hvx⟩⟩
  have heq : (0 : B2Semiring) = b2Unit 0 0 := hvp.symm.trans ((hsat v).trans hvq)
  exact zero_ne_b2Unit 0 0 heq

/-- Step 1 of necessity: if `B2Semiring` satisfies `p ≈ q`, then
$c(\mathbf{p}) = c(\mathbf{q})$. -/
theorem content_eq_of_satisfiesEquation_b2 {α : Type*} [DecidableEq α]
    {p q : addIdempSemiring.Term α} (hsat : SatisfiesEquation B2Semiring p q) :
    content p = content q :=
  Finset.Subset.antisymm (content_subset_of_satisfiesEquation_b2 hsat)
    (content_subset_of_satisfiesEquation_b2 hsat.symm)

/-- Generator inclusion for step 2 of necessity: if `B2Semiring` satisfies `p ≈ q`, then
every generating pair in $\rho_1(\mathbf{p}) \cup \rho_2(\mathbf{p}) \cup \rho_3(\mathbf{p})$
lies in $\rho(\mathbf{q})$. -/
theorem rhoGen_subset_rho_of_satisfiesEquation_b2 {α : Type*} [DecidableEq α]
    {p q : addIdempSemiring.Term α} (hsat : SatisfiesEquation B2Semiring p q)
    {u v : α × EndTag} (hgen : rhoGen p u v) : rho q u v := by
  rcases u with ⟨ux, ui⟩
  rcases v with ⟨vx, vi⟩
  by_contra hnr
  have hc : content p = content q := content_eq_of_satisfiesEquation_b2 hsat
  have huv_p := rhoGen_mem_content hgen
  have hu : ux ∈ content q := hc ▸ huv_p.1
  have hv : vx ∈ content q := hc ▸ huv_p.2
  let c₁ : RhoQuotient q := rhoQuotMk q (⟨ux, hu⟩, ui)
  let c₂ : RhoQuotient q := rhoQuotMk q (⟨vx, hv⟩, vi)
  have hne_c : c₂ ≠ c₁ := fun h ↦ hnr (rho_symm (rhoQuotMk_eq_iff.mp h))
  let φ : RhoQuotient q → Fin 2 := sepMap q c₁
  have hsep : φ c₁ ≠ φ c₂ := sepMap_self_ne q hne_c
  let val : α → B2Semiring := valPhi q φ
  have hq_nz : q.realize val ≠ 0 := realize_valPhi_self_ne_zero q φ
  have hp_zero : p.realize val = 0 := by
    rcases (rhoGen_iff p (ux, ui) (vx, vi)).mp hgen with h1 | h2 | h3
    · rcases (rho1_iff p (ux, ui) (vx, vi)).mp h1 with
        ⟨rfl, rfl, ⟨w₁, hw₁, hhd₁⟩, ⟨w₂, hw₂, hhd₂⟩⟩
      by_cases hl1 : FreeSemigroup.lift val w₁ = 0
      · exact realize_eq_zero_of_exists_wordSupport_zero ⟨w₁, hw₁, hl1⟩
      · by_cases hl2 : FreeSemigroup.lift val w₂ = 0
        · exact realize_eq_zero_of_exists_wordSupport_zero ⟨w₂, hw₂, hl2⟩
        · obtain ⟨hhd1_nz, hr1⟩ := b2Row_lift_of_ne_zero hl1
          obtain ⟨hhd2_nz, hr2⟩ := b2Row_lift_of_ne_zero hl2
          have hval_ne : FreeSemigroup.lift val w₁ ≠ FreeSemigroup.lift val w₂ := fun heq ↦ by
            have hrow_eq : b2Row (FreeSemigroup.lift val w₁) hl1 =
                b2Row (FreeSemigroup.lift val w₂) hl2 := b2Row_eq_of_eq hl1 hl2 heq
            rw [hr1, hr2] at hrow_eq
            have hc1 : b2Row (val w₁.head) hhd1_nz = φ c₁ := by
              change b2Row (val w₁.head) hhd1_nz = φ (rhoQuotMk q (⟨ux, hu⟩, .one))
              rw [← b2Row_valPhi q φ hu (valPhi_ne_zero_of_mem_content q φ hu)]
              exact b2Row_eq_of_eq hhd1_nz (valPhi_ne_zero_of_mem_content q φ hu)
                (congrArg val hhd₁)
            have hc2 : b2Row (val w₂.head) hhd2_nz = φ c₂ := by
              change b2Row (val w₂.head) hhd2_nz = φ (rhoQuotMk q (⟨vx, hv⟩, .one))
              rw [← b2Row_valPhi q φ hv (valPhi_ne_zero_of_mem_content q φ hv)]
              exact b2Row_eq_of_eq hhd2_nz (valPhi_ne_zero_of_mem_content q φ hv)
                (congrArg val hhd₂)
            exact hsep (hc1.symm.trans (hrow_eq.trans hc2))
          exact realize_eq_zero_of_exists_wordSupport_ne hw₁ hw₂ hval_ne
    · rcases (rho2_iff p (ux, ui) (vx, vi)).mp h2 with
        ⟨rfl, rfl, ⟨w₁, hw₁, hlt₁⟩, ⟨w₂, hw₂, hlt₂⟩⟩
      by_cases hl1 : FreeSemigroup.lift val w₁ = 0
      · exact realize_eq_zero_of_exists_wordSupport_zero ⟨w₁, hw₁, hl1⟩
      · by_cases hl2 : FreeSemigroup.lift val w₂ = 0
        · exact realize_eq_zero_of_exists_wordSupport_zero ⟨w₂, hw₂, hl2⟩
        · obtain ⟨hlt1_nz, hc_1⟩ := b2Col_lift_of_ne_zero hl1
          obtain ⟨hlt2_nz, hc_2⟩ := b2Col_lift_of_ne_zero hl2
          have hval_ne : FreeSemigroup.lift val w₁ ≠ FreeSemigroup.lift val w₂ := fun heq ↦ by
            have hcol_eq : b2Col (FreeSemigroup.lift val w₁) hl1 =
                b2Col (FreeSemigroup.lift val w₂) hl2 := b2Col_eq_of_eq hl1 hl2 heq
            rw [hc_1, hc_2] at hcol_eq
            have hc1 : b2Col (val w₁.last) hlt1_nz = φ c₁ := by
              change b2Col (val w₁.last) hlt1_nz = φ (rhoQuotMk q (⟨ux, hu⟩, .two))
              rw [← b2Col_valPhi q φ hu (valPhi_ne_zero_of_mem_content q φ hu)]
              exact b2Col_eq_of_eq hlt1_nz (valPhi_ne_zero_of_mem_content q φ hu)
                (congrArg val hlt₁)
            have hc2 : b2Col (val w₂.last) hlt2_nz = φ c₂ := by
              change b2Col (val w₂.last) hlt2_nz = φ (rhoQuotMk q (⟨vx, hv⟩, .two))
              rw [← b2Col_valPhi q φ hv (valPhi_ne_zero_of_mem_content q φ hv)]
              exact b2Col_eq_of_eq hlt2_nz (valPhi_ne_zero_of_mem_content q φ hv)
                (congrArg val hlt₂)
            exact hsep (hc1.symm.trans (hcol_eq.trans hc2))
          exact realize_eq_zero_of_exists_wordSupport_ne hw₁ hw₂ hval_ne
    · rcases (rho3_iff p (ux, ui) (vx, vi)).mp h3 with ⟨rfl, rfl, w, hw, hadj⟩
      have hxu : val ux ≠ 0 := valPhi_ne_zero_of_mem_content q φ hu
      have hyv : val vx ≠ 0 := valPhi_ne_zero_of_mem_content q φ hv
      have hcol : b2Col (val ux) hxu = φ c₁ := by
        change b2Col (val ux) hxu = φ (rhoQuotMk q (⟨ux, hu⟩, .two))
        rw [b2Col_valPhi q φ hu hxu]
      have hrow : b2Row (val vx) hyv = φ c₂ := by
        change b2Row (val vx) hyv = φ (rhoQuotMk q (⟨vx, hv⟩, .one))
        rw [b2Row_valPhi q φ hv hyv]
      have hcr_ne : b2Col (val ux) hxu ≠ b2Row (val vx) hyv := by
        rw [hcol, hrow]; exact hsep
      exact realize_eq_zero_of_exists_wordSupport_zero
        ⟨w, hw, lift_b2_eq_zero_of_hasAdjPair_col_ne_row hadj hxu hyv hcr_ne⟩
  exact hq_nz ((hsat val).symm.trans hp_zero)

/-- Relation inclusion for step 2 of necessity: if `B2Semiring` satisfies `p ≈ q`, then
$\rho(\mathbf{p}) \subseteq \rho(\mathbf{q})$. -/
theorem rho_subset_of_satisfiesEquation_b2 {α : Type*} [DecidableEq α]
    {p q : addIdempSemiring.Term α} (hsat : SatisfiesEquation B2Semiring p q)
    {u v : α × EndTag} (hr : rho p u v) : rho q u v := by
  have huq : u.1 ∈ content q := content_subset_of_satisfiesEquation_b2 hsat hr.1
  refine (rho_iff_eqvGen_of_mem_content huq).mpr ?_
  have hsub : ∀ x y : α × EndTag, Relation.EqvGen (rhoGen p) x y →
      Relation.EqvGen (rhoGen q) x y := by
    intro x y heqv
    induction heqv with
    | rel _ _ hxy =>
      exact ((rho_iff q _ _).mp (rhoGen_subset_rho_of_satisfiesEquation_b2 hsat hxy)).2.2
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  exact hsub u v ((rho_iff p u v).mp hr).2.2

/-- Step 2 of necessity: if `B2Semiring` satisfies `p ≈ q`, then
$\rho(\mathbf{p}) = \rho(\mathbf{q})$. -/
theorem rho_eq_of_satisfiesEquation_b2 {α : Type*} [DecidableEq α]
    {p q : addIdempSemiring.Term α} (hsat : SatisfiesEquation B2Semiring p q) :
    rho p = rho q :=
  funext fun _ ↦ funext fun _ ↦ propext
    ⟨rho_subset_of_satisfiesEquation_b2 hsat, rho_subset_of_satisfiesEquation_b2 hsat.symm⟩

/-- Step 3 of necessity: if `B2Semiring` satisfies `p ≈ q`, then
$\mathrm{Init}(\mathbf{p}) = \mathrm{Init}(\mathbf{q})$. -/
theorem initClass_eq_of_satisfiesEquation_b2 {α : Type*} [DecidableEq α]
    {p q : addIdempSemiring.Term α} (hsat : SatisfiesEquation B2Semiring p q) :
    initClass p = initClass q := by
  by_contra hne
  have hc : content p = content q := content_eq_of_satisfiesEquation_b2 hsat
  have hrho : rho p = rho q := rho_eq_of_satisfiesEquation_b2 hsat
  have hq_ne : rhoQuotEquiv hc hrho (initQuot p) ≠ initQuot q :=
    fun h ↦ hne ((rhoQuotEquiv_initQuot_eq_iff hc hrho).mp h)
  let φ : RhoQuotient q → Fin 2 := sepMap q (initQuot q)
  have hsep : φ (initQuot q) ≠ φ (rhoQuotEquiv hc hrho (initQuot p)) :=
    sepMap_self_ne q hq_ne
  let val : α → B2Semiring := valPhi q φ
  have hval_p : val = valPhi p (φ ∘ rhoQuotEquiv hc hrho) :=
    (valPhi_comp_rhoQuotEquiv hc hrho φ).symm
  have hp_eval : p.realize val =
      b2Unit (φ (rhoQuotEquiv hc hrho (initQuot p))) (φ (rhoQuotEquiv hc hrho (termQuot p))) := by
    rw [hval_p, realize_valPhi_self]; rfl
  have hq_eval : q.realize val = b2Unit (φ (initQuot q)) (φ (termQuot q)) :=
    realize_valPhi_self q φ
  have heq :
      b2Unit (φ (rhoQuotEquiv hc hrho (initQuot p))) (φ (rhoQuotEquiv hc hrho (termQuot p))) =
        b2Unit (φ (initQuot q)) (φ (termQuot q)) :=
    hp_eval.symm.trans ((hsat val).trans hq_eval)
  exact hsep ((b2Unit_inj.mp heq).1).symm

/-- Step 4 of necessity (dual via transpose involution `star`): if `B2Semiring` satisfies
`p ≈ q`, then $\mathrm{Term}(\mathbf{p}) = \mathrm{Term}(\mathbf{q})$. -/
theorem termClass_eq_of_satisfiesEquation_b2 {α : Type*} [DecidableEq α]
    {p q : addIdempSemiring.Term α} (hsat : SatisfiesEquation B2Semiring p q) :
    termClass p = termClass q := by
  have hinit := initClass_eq_of_satisfiesEquation_b2
    ((satisfiesEquation_b2_reverse_iff p q).mpr hsat)
  ext ⟨x, i⟩
  have hx := Set.ext_iff.mp hinit (x, i.swap)
  rwa [mem_initClass_reverse_iff, mem_initClass_reverse_iff, EndTag.swap_swap] at hx

/-- Necessity of the four $B_2$-invariants: every semiring identity holding in `B2Semiring`
satisfies `SameB2Invariants`. -/
theorem sameB2Invariants_of_satisfiesEquation_b2 {α : Type*} [DecidableEq α]
    {p q : addIdempSemiring.Term α} (hsat : SatisfiesEquation B2Semiring p q) :
    SameB2Invariants p q :=
  (sameB2Invariants_iff p q).mpr
    ⟨content_eq_of_satisfiesEquation_b2 hsat,
     rho_eq_of_satisfiesEquation_b2 hsat,
     initClass_eq_of_satisfiesEquation_b2 hsat,
     termClass_eq_of_satisfiesEquation_b2 hsat⟩

end Necessity

/-! ### 5. Separation and Non-Vacuity Witnesses -/

section Witnesses

/-- Content separation witness: `x * y ≈ x` fails in `B2Semiring` because `y ∈ content (x * y)`
is absent from `content x`. -/
theorem not_satisfiesEquation_b2_mul_var :
    ¬ SatisfiesEquation B2Semiring
      (AddIdempSemiring.mulTerm (.var (0 : Fin 2)) (.var 1)) (.var 0) := by
  intro hsat
  have hsub := content_subset_of_satisfiesEquation_b2 hsat
  have hmem : (1 : Fin 2) ∈ content (Term.var (0 : Fin 2) : addIdempSemiring.Term (Fin 2)) :=
    hsub (by simp)
  simp at hmem

/-- `rho`-separation witness: `x * y ≈ y * x` fails in `B2Semiring` because
`rho3 (x * y)` separates `(0, 2)` and `(1, 1)` from `rho (y * x)`. -/
theorem not_satisfiesEquation_b2_comm_mul :
    ¬ SatisfiesEquation B2Semiring
      (AddIdempSemiring.mulTerm (.var (0 : Fin 2)) (.var 1))
      (AddIdempSemiring.mulTerm (.var 1) (.var 0)) := by
  intro hsat
  have hv := hsat ![e12, e11]
  simp only [AddIdempSemiring.realize_mulTerm, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hv
  have h1 : e12 * e11 = 0 := b2Unit_mul_b2Unit_of_ne (by decide : (1 : Fin 2) ≠ 0)
  have h2 : e11 * e12 = e12 := b2Unit_mul_b2Unit_same 0 0 1
  rw [h1, h2] at hv
  exact zero_ne_b2Unit 0 1 hv

/-- `Init`-separation witness: `x * y ≈ x * y + y * y` fails in `B2Semiring` despite equal
contents, while `x² y² ≈ y² x²` holds in `B2Semiring` (matching `SameB2Invariants`). -/
theorem exists_b2_satisfied_and_refuted_identities :
    SatisfiesEquation B2Semiring
      (AddIdempSemiring.mulTerm
        (AddIdempSemiring.mulTerm (.var (0 : Fin 2)) (.var 0))
        (AddIdempSemiring.mulTerm (.var 1) (.var 1)))
      (AddIdempSemiring.mulTerm
        (AddIdempSemiring.mulTerm (.var (1 : Fin 2)) (.var 1))
        (AddIdempSemiring.mulTerm (.var 0) (.var 0))) ∧
      ¬ SatisfiesEquation B2Semiring
        (AddIdempSemiring.mulTerm (.var (0 : Fin 2)) (.var 1))
        (AddIdempSemiring.addTerm
          (AddIdempSemiring.mulTerm (.var (0 : Fin 2)) (.var 1))
          (AddIdempSemiring.mulTerm (.var 1) (.var 1))) := by
  refine ⟨fun v ↦ ?_, fun hsat ↦ ?_⟩
  · simp only [AddIdempSemiring.realize_mulTerm, Term.realize_var]
    exact b2_sq_comm (v 0) (v 1)
  · have hv := hsat ![e12, e22]
    simp only [AddIdempSemiring.realize_mulTerm, AddIdempSemiring.realize_addTerm,
      Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    have h1 : e12 * e22 = e12 := b2Unit_mul_b2Unit_same 0 1 1
    have h2 : e22 * e22 = e22 := b2Unit_mul_b2Unit_same 1 1 1
    have hadd : e12 + e22 = 0 := by
      rw [b2_add_eq]
      split_ifs with heq
      · exact absurd (b2Unit_inj.mp heq).1 (by decide)
      · rfl
    rw [h1, h2, hadd] at hv
    exact b2Unit_ne_zero 0 1 hv

end Witnesses

end Papers.arxiv_2604_01706
