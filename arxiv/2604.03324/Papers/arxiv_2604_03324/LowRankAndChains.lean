module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi,
"The first fatal axiom for weakened sequential products on finite MV-effect algebras: Local
obstruction, exact low-rank classification, and the rank-one boundary case",
arXiv:2604.03324 (v1), https://arxiv.org/abs/2604.03324v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_03324.Obstruction
public import Papers.arxiv_2604_03324.HomogeneousPowers

/-!
# Exact `(S1)`–`(S3)` Classification on $B_2$ and Rank-One Chain Collapse

This module formalizes Sections 6 and 7 of `arXiv:2604.03324v1`
(`finite_mv_sequential_article_novelty.tex`, lines 485–646):

1. **Exact low-rank `(S1)`–`(S3)` classification on $B_2 := E_{(1,1)} = \{0, p, q, 1\}$**:
   - characterization in terms of nonzero additive maps $A, B : B_2 \to B_2$ satisfying the
     cross-zero condition $A(q) = 0 \iff B(p) = 0$;
   - equivalent orthogonal-pair parameterization $(u, v) = (A(p), A(q))$ and
     $(s, t) = (B(p), B(q))$ with $u \perp v$, $s \perp t$, $(u, v) \neq (0, 0)$,
     $(s, t) \neq (0, 0)$, and $v = 0 \iff s = 0$;
   - exact count $3 \cdot 3 + 5 \cdot 5 = 34$ `(S1)`–`(S3)` operations on $B_2$.
2. **Finite chains $C_n$ as the rank-one boundary case**:
   - for $n \ge 1$, $\sigma_n$ (`sigmaOp`) is the unique `(S1)`–`(S3)` operation on $C_n$;
   - complete stage-by-stage collapse on $C_n$ ($n \ge 1$): $2^n$ `(S1)`+`(S2)` operations,
     $1$ `(S1)`–`(S3)` operation ($\sigma_n$), $0$ `(S1)`–`(S4)` operations for $n \ge 2$, and
     existence of a Gudder–Greechie sequential product iff $n = 1$.

## Main declarations

- `Papers.arxiv_2604_03324.B2`, `Papers.arxiv_2604_03324.atomP`,
  `Papers.arxiv_2604_03324.atomQ`, `Papers.arxiv_2604_03324.B2S123Param`.
- `Papers.arxiv_2604_03324.isS123_B2_iff_additive_rows`,
  `Papers.arxiv_2604_03324.b2S123EquivParam`,
  `Papers.arxiv_2604_03324.card_isS123_B2`,
  `Papers.arxiv_2604_03324.exists_isS123_ne_sigmaOp_B2`: Theorem 6.1 and Remark 6.2.
- `Papers.arxiv_2604_03324.isS123_chain_iff_eq_sigmaOp`,
  `Papers.arxiv_2604_03324.existsUnique_isS123_chain`: Proposition 7.1.
- `Papers.arxiv_2604_03324.card_s12_chain`,
  `Papers.arxiv_2604_03324.not_exists_isS1234_chain`,
  `Papers.arxiv_2604_03324.exists_isSequentialProduct_chain_iff`,
  `Papers.arxiv_2604_03324.chain_collapse`: Corollary 7.2.

## Source correspondence

- `\label{thm:B2-S123-classification}`, `\label{eq:B2-row-form}`
  (`finite_mv_sequential_article_novelty.tex:488–582`): `B2`, `atomP`, `atomQ`, `B2S123Param`,
  `isS123_B2_iff_additive_rows`, `b2S123EquivParam`, `card_isS123_B2`.
- `\label{rem:B2-contrast}` (`finite_mv_sequential_article_novelty.tex:584–586`):
  `exists_isS123_ne_sigmaOp_B2`.
- `\label{prop:chain-s123-unique}`, `\label{eq:sigma-chain}`
  (`finite_mv_sequential_article_novelty.tex:601–624`): `isS123_chain_iff_eq_sigmaOp`,
  `existsUnique_isS123_chain`.
- `\label{cor:chain-collapse}` (`finite_mv_sequential_article_novelty.tex:628–642`):
  `card_s12_chain`, `not_exists_isS1234_chain`, `exists_isSequentialProduct_chain_iff`,
  `chain_collapse`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03324

open PaperLib
open EffectAlgebra

/-! ### 1. Exact Low-Rank `(S1)`–`(S3)` Classification on $B_2$ (Section 6) -/

section RankTwoB2

/-- The four-element Boolean algebra $B_2 := E_{(1,1)} = \{0, p, q, 1\}$
(`finite_mv_sequential_article_novelty.tex:489–492`). -/
abbrev B2 : Type :=
  SimplicialInterval ![1, 1]

/-- First atom $p := (1, 0) \in B_2$. -/
def atomP : B2 :=
  ⟨![1, 0], fun i ↦ by fin_cases i <;> simp⟩

/-- Second atom $q := (0, 1) \in B_2$. -/
def atomQ : B2 :=
  ⟨![0, 1], fun i ↦ by fin_cases i <;> simp⟩

@[simp] theorem atomP_zero : atomP 0 = 1 := by rfl
@[simp] theorem atomP_one : atomP 1 = 0 := by rfl
@[simp] theorem atomQ_zero : atomQ 0 = 0 := by rfl
@[simp] theorem atomQ_one : atomQ 1 = 1 := by rfl

/-- In $B_2$, $p \oplus q = 1$. -/
theorem padd_atomP_atomQ : padd atomP atomQ = some (1 : B2) := by
  rw [SimplicialInterval.padd_eq_some_iff]
  intro i
  fin_cases i <;> rfl

/-- Exhaustive four-element decomposition $B_2 = \{0, p, q, 1\}$. -/
theorem b2_cases (x : B2) : x = 0 ∨ x = atomP ∨ x = atomQ ∨ x = 1 := by
  have h0 : x 0 ≤ 1 := by simpa using x.apply_le_bound 0
  have h1 : x 1 ≤ 1 := by simpa using x.apply_le_bound 1
  rcases (by omega : x 0 = 0 ∨ x 0 = 1) with hx0 | hx0 <;>
    rcases (by omega : x 1 = 0 ∨ x 1 = 1) with hx1 | hx1
  · left; ext i; fin_cases i <;> simp [hx0, hx1]
  · right; right; left; ext i; fin_cases i <;> simp [hx0, hx1]
  · right; left; ext i; fin_cases i <;> simp [hx0, hx1]
  · right; right; right; ext i; fin_cases i <;> simp [hx0, hx1]

theorem atomP_ne_zero : atomP ≠ (0 : B2) := by
  intro h; have := congrArg (fun x : B2 ↦ x 0) h; simp at this

theorem atomQ_ne_zero : atomQ ≠ (0 : B2) := by
  intro h; have := congrArg (fun x : B2 ↦ x 1) h; simp at this

theorem one_ne_zero_B2 : (1 : B2) ≠ 0 := by
  intro h; have := congrArg (fun x : B2 ↦ x 0) h; simp at this

theorem atomP_ne_atomQ : atomP ≠ atomQ := by
  intro h; have := congrArg (fun x : B2 ↦ x 0) h; simp at this

theorem atomP_ne_one : atomP ≠ (1 : B2) := by
  intro h; have := congrArg (fun x : B2 ↦ x 1) h; simp at this

theorem atomQ_ne_one : atomQ ≠ (1 : B2) := by
  intro h; have := congrArg (fun x : B2 ↦ x 0) h; simp at this

/-- Additive map $B_2 \to B_2$ determined by an orthogonal pair $(u, v)$ (`tex:494`). -/
def b2AddMap (u v : B2) (huv : Orthogonal u v) (x : B2) : B2 where
  toFun i := u i * x 0 + v i * x 1
  le_bound i := by
    have horth := SimplicialInterval.orthogonal_iff_forall_add_le.mp huv i
    have hx0 : x 0 ≤ 1 := by simpa using x.apply_le_bound 0
    have hx1 : x 1 ≤ 1 := by simpa using x.apply_le_bound 1
    have hu_le : u i * x 0 ≤ u i * 1 := Nat.mul_le_mul_left (u i) hx0
    have hv_le : v i * x 1 ≤ v i * 1 := Nat.mul_le_mul_left (v i) hx1
    omega

@[simp]
theorem b2AddMap_zero (u v : B2) (huv : Orthogonal u v) : b2AddMap u v huv 0 = 0 := by
  ext i; simp [b2AddMap]

@[simp]
theorem b2AddMap_atomP (u v : B2) (huv : Orthogonal u v) : b2AddMap u v huv atomP = u := by
  ext i; simp [b2AddMap]

@[simp]
theorem b2AddMap_atomQ (u v : B2) (huv : Orthogonal u v) : b2AddMap u v huv atomQ = v := by
  ext i; simp [b2AddMap]

@[simp]
theorem b2AddMap_one (u v : B2) (huv : Orthogonal u v) : b2AddMap u v huv 1 = oadd u v := by
  ext i
  rw [SimplicialInterval.oadd_apply_of_orthogonal huv]
  simp [b2AddMap]

theorem isEffectAdditive_b2AddMap (u v : B2) (huv : Orthogonal u v) :
    IsEffectAdditive (b2AddMap u v huv) := by
  rw [isEffectAdditive_def]
  intro x y z hxyz
  rw [SimplicialInterval.padd_eq_some_iff] at hxyz ⊢
  intro i
  have h0 := hxyz 0
  have h1 := hxyz 1
  simp only [b2AddMap, SimplicialInterval.coe_mk]
  rw [← h0, ← h1, Nat.mul_add, Nat.mul_add]
  omega

private lemma b2_additive_eq_b2AddMap {L : B2 → B2} (hL : IsEffectAdditive L) :
    ∃ huv : Orthogonal (L atomP) (L atomQ), L = b2AddMap (L atomP) (L atomQ) huv := by
  have hp := (isEffectAdditive_def L).mp hL padd_atomP_atomQ
  have huv : Orthogonal (L atomP) (L atomQ) := orthogonal_of_padd_eq_some hp
  refine ⟨huv, funext fun x ↦ ?_⟩
  rcases b2_cases x with rfl | rfl | rfl | rfl
  · rw [hL.map_zero, b2AddMap_zero]
  · simp
  · simp
  · rw [← oadd_eq_of_padd_eq_some hp, b2AddMap_one]

private lemma b2_additive_ne_zero_iff {L : B2 → B2} (hL : IsEffectAdditive L) :
    L ≠ 0 ↔ (L atomP, L atomQ) ≠ (0, 0) := by
  obtain ⟨huv, hLeq⟩ := b2_additive_eq_b2AddMap hL
  constructor
  · intro hne hpair
    apply hne
    funext x
    have hp0 : L atomP = 0 := congrArg Prod.fst hpair
    have hq0 : L atomQ = 0 := congrArg Prod.snd hpair
    rw [hLeq]
    ext i
    simp [b2AddMap, hp0, hq0]
  · intro hpair hzero
    apply hpair
    have hp0 : L atomP = 0 := congrFun hzero atomP
    have hq0 : L atomQ = 0 := congrFun hzero atomQ
    exact Prod.ext hp0 hq0

private lemma b2_additive_apply_one_ne_zero {L : B2 → B2} (hL : IsEffectAdditive L)
    (hne : L ≠ 0) : L 1 ≠ 0 := by
  have hp := (isEffectAdditive_def L).mp hL padd_atomP_atomQ
  intro h10
  rw [h10] at hp
  have hp0 : L atomP = 0 := EffectAlgebra.le_zero_iff.mp (le_of_padd_eq_some hp)
  have hq0 : L atomQ = 0 :=
    EffectAlgebra.le_zero_iff.mp (le_of_padd_eq_some (padd_comm (L atomP) (L atomQ) ▸ hp))
  exact (b2_additive_ne_zero_iff hL).mp hne (Prod.ext hp0 hq0)

/-- Construct a binary operation on $B_2$ from its middle rows $A, B : B_2 \to B_2$ according to
`\label{eq:B2-row-form}` (`finite_mv_sequential_article_novelty.tex:506–509`). -/
def b2RowOp (A B : B2 → B2) (a x : B2) : B2 :=
  if a = 0 then 0
  else if a = atomP then A x
  else if a = atomQ then B x
  else x

@[simp] theorem b2RowOp_zero (A B : B2 → B2) (x : B2) : b2RowOp A B 0 x = 0 := by rfl

@[simp]
theorem b2RowOp_atomP (A B : B2 → B2) (x : B2) : b2RowOp A B atomP x = A x := by
  simp [b2RowOp, atomP_ne_zero]

@[simp]
theorem b2RowOp_atomQ (A B : B2 → B2) (x : B2) : b2RowOp A B atomQ x = B x := by
  simp [b2RowOp, atomQ_ne_zero, atomP_ne_atomQ.symm]

@[simp]
theorem b2RowOp_one (A B : B2 → B2) (x : B2) : b2RowOp A B 1 x = x := by
  simp [b2RowOp, one_ne_zero_B2, atomP_ne_one.symm, atomQ_ne_one.symm]

/-- **Theorem 6.1 (Additive-row classification on $B_2$)** (`\label{thm:B2-S123-classification}`,
`finite_mv_sequential_article_novelty.tex:496–509`): a binary operation `op` on $B_2$ satisfies
`(S1)`, `(S2)`, and `(S3)` if and only if there exist nonzero additive maps $A, B : B_2 \to B_2$
with $A(q) = 0 \iff B(p) = 0$ such that `0 ∘ x = 0`, `p ∘ x = A x`, `q ∘ x = B x`, and `1 ∘ x = x`
for all $x \in B_2$. -/
theorem isS123_B2_iff_additive_rows {op : B2 → B2 → B2} :
    IsS123 op ↔
      ∃ A B : B2 → B2,
        IsEffectAdditive A ∧ A ≠ 0 ∧
        IsEffectAdditive B ∧ B ≠ 0 ∧
        (A atomQ = 0 ↔ B atomP = 0) ∧
        ∀ x : B2, op 0 x = 0 ∧ op atomP x = A x ∧ op atomQ x = B x ∧ op 1 x = x := by
  constructor
  · intro hop
    obtain ⟨hS1, hS2, hS3⟩ := isS123_iff.mp hop
    have hA_add : IsEffectAdditive (op atomP) := isS1_iff.mp hS1 atomP
    have hB_add : IsEffectAdditive (op atomQ) := isS1_iff.mp hS1 atomQ
    have hA_ne : op atomP ≠ 0 := by
      intro hA0
      have hp1 : op atomP 1 = 0 := congrFun hA0 1
      have h1p : op 1 atomP = 0 := isS3_iff_eq_zero.mp hS3 atomP 1 hp1
      rw [isS2_iff.mp hS2 atomP] at h1p
      exact atomP_ne_zero h1p
    have hB_ne : op atomQ ≠ 0 := by
      intro hB0
      have hq1 : op atomQ 1 = 0 := congrFun hB0 1
      have h1q : op 1 atomQ = 0 := isS3_iff_eq_zero.mp hS3 atomQ 1 hq1
      rw [isS2_iff.mp hS2 atomQ] at h1q
      exact atomQ_ne_zero h1q
    have hcross : op atomP atomQ = 0 ↔ op atomQ atomP = 0 :=
      ⟨isS3_iff_eq_zero.mp hS3 atomP atomQ, isS3_iff_eq_zero.mp hS3 atomQ atomP⟩
    exact ⟨op atomP, op atomQ, hA_add, hA_ne, hB_add, hB_ne, hcross,
      fun x ↦ ⟨hop.zero_op_right x, rfl, rfl, isS2_iff.mp hS2 x⟩⟩
  · rintro ⟨A, B, hA_add, hA_ne, hB_add, hB_ne, hcross, hrows⟩
    have hop_eq : op = b2RowOp A B := by
      funext a x
      rcases b2_cases a with rfl | rfl | rfl | rfl
      · simp [(hrows x).1]
      · simp [(hrows x).2.1]
      · simp [(hrows x).2.2.1]
      · simp [(hrows x).2.2.2]
    rw [hop_eq, isS123_iff, isS1_iff, isS2_iff, isS3_iff_eq_zero]
    refine ⟨?_, fun x ↦ b2RowOp_one A B x, ?_⟩
    · intro a
      rcases b2_cases a with rfl | rfl | rfl | rfl
      · rw [isEffectAdditive_def]
        intro x y z _
        simp
      · have heq : b2RowOp A B atomP = A := funext (b2RowOp_atomP A B)
        rwa [heq]
      · have heq : b2RowOp A B atomQ = B := funext (b2RowOp_atomQ A B)
        rwa [heq]
      · rw [isEffectAdditive_def]
        intro x y z hxyz
        simpa using hxyz
    · intro a b hab
      have hzero_right : ∀ c : B2, b2RowOp A B c 0 = 0 := by
        intro c
        rcases b2_cases c with rfl | rfl | rfl | rfl
        · rfl
        · simpa using hA_add.map_zero
        · simpa using hB_add.map_zero
        · rfl
      rcases b2_cases a with rfl | rfl | rfl | rfl
      · exact hzero_right b
      · rw [b2RowOp_atomP] at hab
        rcases b2_cases b with rfl | rfl | rfl | rfl
        · rfl
        · simpa using hab
        · simpa using hcross.mp hab
        · exact absurd hab (b2_additive_apply_one_ne_zero hA_add hA_ne)
      · rw [b2RowOp_atomQ] at hab
        rcases b2_cases b with rfl | rfl | rfl | rfl
        · rfl
        · simpa using hcross.mpr hab
        · simpa using hab
        · exact absurd hab (b2_additive_apply_one_ne_zero hB_add hB_ne)
      · rw [b2RowOp_one] at hab
        subst hab
        rfl

/-- Parameter space of pairs of nonzero orthogonal pairs $((u, v), (s, t))$ in $B_2$ satisfying
$v = 0 \iff s = 0$ (`\label{thm:B2-S123-classification}`, lines 510–517). -/
abbrev B2S123Param : Type :=
  {p : (B2 × B2) × (B2 × B2) //
    Orthogonal p.1.1 p.1.2 ∧ p.1 ≠ (0, 0) ∧
    Orthogonal p.2.1 p.2.2 ∧ p.2 ≠ (0, 0) ∧
    (p.1.2 = 0 ↔ p.2.1 = 0)}

/-- Bijection between `(S1)`–`(S3)` operations on $B_2$ and orthogonal-pair parameters
`B2S123Param`. -/
def b2S123EquivParam : {op : B2 → B2 → B2 // IsS123 op} ≃ B2S123Param where
  toFun op :=
    ⟨((op.1 atomP atomP, op.1 atomP atomQ), (op.1 atomQ atomP, op.1 atomQ atomQ)), by
      obtain ⟨A, B, hA_add, hA_ne, hB_add, hB_ne, hcross, hrows⟩ :=
        isS123_B2_iff_additive_rows.mp op.2
      have hAp : op.1 atomP atomP = A atomP := (hrows atomP).2.1
      have hAq : op.1 atomP atomQ = A atomQ := (hrows atomQ).2.1
      have hBp : op.1 atomQ atomP = B atomP := (hrows atomP).2.2.1
      have hBq : op.1 atomQ atomQ = B atomQ := (hrows atomQ).2.2.1
      obtain ⟨hA_orth, _⟩ := b2_additive_eq_b2AddMap hA_add
      obtain ⟨hB_orth, _⟩ := b2_additive_eq_b2AddMap hB_add
      rw [hAp, hAq, hBp, hBq]
      exact ⟨hA_orth, (b2_additive_ne_zero_iff hA_add).mp hA_ne,
        hB_orth, (b2_additive_ne_zero_iff hB_add).mp hB_ne, hcross⟩⟩
  invFun p :=
    ⟨b2RowOp (b2AddMap p.1.1.1 p.1.1.2 p.2.1) (b2AddMap p.1.2.1 p.1.2.2 p.2.2.2.1), by
      rw [isS123_B2_iff_additive_rows]
      refine ⟨b2AddMap p.1.1.1 p.1.1.2 p.2.1, b2AddMap p.1.2.1 p.1.2.2 p.2.2.2.1,
        isEffectAdditive_b2AddMap _ _ p.2.1, ?_,
        isEffectAdditive_b2AddMap _ _ p.2.2.2.1, ?_, ?_, fun x ↦ ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [b2_additive_ne_zero_iff (isEffectAdditive_b2AddMap _ _ p.2.1),
          b2AddMap_atomP, b2AddMap_atomQ]
        exact p.2.2.1
      · rw [b2_additive_ne_zero_iff (isEffectAdditive_b2AddMap _ _ p.2.2.2.1),
          b2AddMap_atomP, b2AddMap_atomQ]
        exact p.2.2.2.2.1
      · rw [b2AddMap_atomQ, b2AddMap_atomP]
        exact p.2.2.2.2.2
      · exact b2RowOp_zero _ _ x
      · exact b2RowOp_atomP _ _ x
      · exact b2RowOp_atomQ _ _ x
      · exact b2RowOp_one _ _ x⟩
  left_inv op := by
    apply Subtype.ext
    obtain ⟨A, B, hA_add, _, hB_add, _, _, hrows⟩ := isS123_B2_iff_additive_rows.mp op.2
    obtain ⟨_, hA_eq⟩ := b2_additive_eq_b2AddMap hA_add
    obtain ⟨_, hB_eq⟩ := b2_additive_eq_b2AddMap hB_add
    funext a x
    dsimp only
    rcases b2_cases a with rfl | rfl | rfl | rfl
    · exact (hrows x).1.symm
    · rw [b2RowOp_atomP, (hrows x).2.1]
      conv_rhs => rw [hA_eq]
      ext i
      simp [b2AddMap, (hrows atomP).2.1, (hrows atomQ).2.1]
    · rw [b2RowOp_atomQ, (hrows x).2.2.1]
      conv_rhs => rw [hB_eq]
      ext i
      simp [b2AddMap, (hrows atomP).2.2.1, (hrows atomQ).2.2.1]
    · rw [b2RowOp_one, (hrows x).2.2.2]
  right_inv p := by
    apply Subtype.ext
    ext <;> simp

private abbrev B2OrthSecondZero : Type :=
  {uv : B2 × B2 // Orthogonal uv.1 uv.2 ∧ uv ≠ (0, 0) ∧ uv.2 = 0}

private abbrev B2OrthSecondNonzero : Type :=
  {uv : B2 × B2 // Orthogonal uv.1 uv.2 ∧ uv ≠ (0, 0) ∧ uv.2 ≠ 0}

private abbrev B2OrthFirstZero : Type :=
  {st : B2 × B2 // Orthogonal st.1 st.2 ∧ st ≠ (0, 0) ∧ st.1 = 0}

private abbrev B2OrthFirstNonzero : Type :=
  {st : B2 × B2 // Orthogonal st.1 st.2 ∧ st ≠ (0, 0) ∧ st.1 ≠ 0}

private def b2OrthFirstZeroEquiv : B2OrthFirstZero ≃ B2OrthSecondZero where
  toFun st :=
    ⟨(st.1.2, st.1.1), st.2.1.symm,
      fun h ↦ st.2.2.1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), st.2.2.2⟩
  invFun uv :=
    ⟨(uv.1.2, uv.1.1), uv.2.1.symm,
      fun h ↦ uv.2.2.1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), uv.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def b2OrthFirstNonzeroEquiv : B2OrthFirstNonzero ≃ B2OrthSecondNonzero where
  toFun st :=
    ⟨(st.1.2, st.1.1), st.2.1.symm,
      fun h ↦ st.2.2.1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), st.2.2.2⟩
  invFun uv :=
    ⟨(uv.1.2, uv.1.1), uv.2.1.symm,
      fun h ↦ uv.2.2.1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), uv.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def b2ParamSplitEquiv :
    B2S123Param ≃
      (B2OrthSecondZero × B2OrthFirstZero) ⊕ (B2OrthSecondNonzero × B2OrthFirstNonzero) where
  toFun p :=
    if hv : p.1.1.2 = 0 then
      Sum.inl (⟨p.1.1, p.2.1, p.2.2.1, hv⟩,
        ⟨p.1.2, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.mp hv⟩)
    else
      Sum.inr (⟨p.1.1, p.2.1, p.2.2.1, hv⟩,
        ⟨p.1.2, p.2.2.2.1, p.2.2.2.2.1, fun hs ↦ hv (p.2.2.2.2.2.mpr hs)⟩)
  invFun s :=
    match s with
    | Sum.inl ⟨uv, st⟩ =>
      ⟨(uv.1, st.1), uv.2.1, uv.2.2.1, st.2.1, st.2.2.1,
        ⟨fun _ ↦ st.2.2.2, fun _ ↦ uv.2.2.2⟩⟩
    | Sum.inr ⟨uv, st⟩ =>
      ⟨(uv.1, st.1), uv.2.1, uv.2.2.1, st.2.1, st.2.2.1,
        ⟨fun h ↦ absurd h uv.2.2.2, fun h ↦ absurd h st.2.2.2⟩⟩
  left_inv p := by
    by_cases hv : p.1.1.2 = 0 <;> simp [hv]
  right_inv s := by
    rcases s with ⟨uv, st⟩ | ⟨uv, st⟩
    · simp [uv.2.2.2]
    · simp [uv.2.2.2]

private lemma card_b2OrthSecondZero : Nat.card B2OrthSecondZero = 3 := by
  let s : Finset (B2 × B2) := {(atomP, 0), (atomQ, 0), (1, 0)}
  rw [Nat.subtype_card s]
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [atomQ_ne_one]
    · simp [atomP_ne_atomQ, atomP_ne_one]
  · rintro ⟨u, v⟩
    simp only [s, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨orthogonal_zero_right atomP, fun h ↦ atomP_ne_zero (congrArg Prod.fst h), rfl⟩
      · exact ⟨orthogonal_zero_right atomQ, fun h ↦ atomQ_ne_zero (congrArg Prod.fst h), rfl⟩
      · exact ⟨orthogonal_zero_right 1, fun h ↦ one_ne_zero_B2 (congrArg Prod.fst h), rfl⟩
    · rintro ⟨_, hne, rfl⟩
      rcases b2_cases u with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · simp
      · simp
      · simp

private lemma card_b2OrthSecondNonzero : Nat.card B2OrthSecondNonzero = 5 := by
  let s : Finset (B2 × B2) :=
    {(0, atomP), (0, atomQ), (0, 1), (atomP, atomQ), (atomQ, atomP)}
  rw [Nat.subtype_card s]
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [atomP_ne_atomQ]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨h0, _⟩ | ⟨h0, _⟩)
      · exact atomP_ne_zero h0.symm
      · exact atomQ_ne_zero h0.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨_, hq⟩ | ⟨h0, _⟩ | ⟨h0, _⟩)
      · exact atomQ_ne_one hq
      · exact atomP_ne_zero h0.symm
      · exact atomQ_ne_zero h0.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨_, hp⟩ | ⟨_, hp⟩ | ⟨h0, _⟩ | ⟨h0, _⟩)
      · exact atomP_ne_atomQ hp
      · exact atomP_ne_one hp
      · exact atomP_ne_zero h0.symm
      · exact atomQ_ne_zero h0.symm
  · rintro ⟨u, v⟩
    simp only [s, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    have hpq_orth : Orthogonal atomP atomQ := orthogonal_of_padd_eq_some padd_atomP_atomQ
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨orthogonal_zero_left atomP,
          fun h ↦ atomP_ne_zero (congrArg Prod.snd h), atomP_ne_zero⟩
      · exact ⟨orthogonal_zero_left atomQ,
          fun h ↦ atomQ_ne_zero (congrArg Prod.snd h), atomQ_ne_zero⟩
      · exact ⟨orthogonal_zero_left 1,
          fun h ↦ one_ne_zero_B2 (congrArg Prod.snd h), one_ne_zero_B2⟩
      · exact ⟨hpq_orth, fun h ↦ atomP_ne_zero (congrArg Prod.fst h), atomQ_ne_zero⟩
      · exact ⟨hpq_orth.symm, fun h ↦ atomQ_ne_zero (congrArg Prod.fst h), atomP_ne_zero⟩
    · rintro ⟨horth, _, hv0⟩
      have hcoord := SimplicialInterval.orthogonal_iff_forall_add_le.mp horth
      rcases b2_cases u with rfl | rfl | rfl | rfl <;>
        rcases b2_cases v with rfl | rfl | rfl | rfl
      · exact absurd rfl hv0
      · simp
      · simp
      · simp
      · exact absurd rfl hv0
      · exfalso; have h0 := hcoord 0; simp at h0
      · simp
      · exfalso; have h0 := hcoord 0; simp at h0
      · exact absurd rfl hv0
      · simp
      · exfalso; have h1 := hcoord 1; simp at h1
      · exfalso; have h1 := hcoord 1; simp at h1
      · exact absurd rfl hv0
      · exfalso; have h0 := hcoord 0; simp at h0
      · exfalso; have h1 := hcoord 1; simp at h1
      · exfalso; have h0 := hcoord 0; simp at h0

/-- **Theorem 6.1 (Exact count on $B_2$)** (`\label{thm:B2-S123-classification}`,
`finite_mv_sequential_article_novelty.tex:518, 570–581`): there are exactly $34$ binary operations
on $B_2$ satisfying `(S1)`, `(S2)`, and `(S3)`. -/
theorem card_isS123_B2 : Nat.card {op : B2 → B2 → B2 // IsS123 op} = 34 := by
  have h1 : Finite B2OrthSecondZero :=
    Nat.finite_of_card_ne_zero (by rw [card_b2OrthSecondZero]; decide)
  have h2 : Finite B2OrthFirstZero := Finite.of_equiv _ b2OrthFirstZeroEquiv.symm
  have h3 : Finite B2OrthSecondNonzero :=
    Nat.finite_of_card_ne_zero (by rw [card_b2OrthSecondNonzero]; decide)
  have h4 : Finite B2OrthFirstNonzero := Finite.of_equiv _ b2OrthFirstNonzeroEquiv.symm
  rw [Nat.card_congr b2S123EquivParam, Nat.card_congr b2ParamSplitEquiv, Nat.card_sum,
    Nat.card_prod, Nat.card_prod, Nat.card_congr b2OrthFirstZeroEquiv,
    Nat.card_congr b2OrthFirstNonzeroEquiv, card_b2OrthSecondZero, card_b2OrthSecondNonzero]

/-- **Remark 6.2** (`\label{rem:B2-contrast}`,
`finite_mv_sequential_article_novelty.tex:584–586`): $B_2$ already admits `(S1)`–`(S3)` operations
distinct from $\sigma_{B_2}$. -/
theorem exists_isS123_ne_sigmaOp_B2 : ∃ op : B2 → B2 → B2, IsS123 op ∧ op ≠ sigmaOp := by
  by_contra hall
  push Not at hall
  have huniq : Nat.card {op : B2 → B2 → B2 // IsS123 op} = 1 :=
    Nat.card_eq_one_iff_exists.mpr
      ⟨⟨sigmaOp, isS123_sigmaOp B2⟩, fun op ↦ Subtype.ext (hall op.1 op.2)⟩
  rw [card_isS123_B2] at huniq
  omega

end RankTwoB2

/-! ### 2. Finite Chains as the Rank-One Boundary Case (Section 7) -/

section RankOneChains

/-- **Proposition 7.1 (iff form)** (`\label{prop:chain-s123-unique}`,
`finite_mv_sequential_article_novelty.tex:601–610`): for every $n \ge 1$, a binary operation on
`Chain n` satisfies `(S1)`, `(S2)`, and `(S3)` if and only if it equals `sigmaOp`. -/
theorem isS123_chain_iff_eq_sigmaOp {n : ℕ} (hn : 1 ≤ n) {op : Chain n → Chain n → Chain n} :
    IsS123 op ↔ op = sigmaOp := by
  refine ⟨fun hop ↦ ?_, fun h ↦ h ▸ isS123_sigmaOp (Chain n)⟩
  obtain ⟨hS1, hS2, hS3⟩ := isS123_iff.mp hop
  funext a b
  by_cases ha : a = 0
  · subst ha
    rw [hop.zero_op_right b, sigmaOp_zero_left]
  · rw [sigmaOp_of_ne_zero ha]
    rcases (isEffectAdditive_chain_iff (by omega : 0 < n)).mp (isS1_iff.mp hS1 a) with h0 | hid
    · exfalso
      have ha1 : op a 1 = 0 := congrFun h0 1
      have h1a : op 1 a = 0 := isS3_iff_eq_zero.mp hS3 a 1 ha1
      rw [isS2_iff.mp hS2 a] at h1a
      exact ha h1a
    · exact congrFun hid b

/-- **Proposition 7.1 (unique existence form)**: for every
$n \ge 1$, `sigmaOp` is the unique `(S1)`–`(S3)` operation on `Chain n`. -/
theorem existsUnique_isS123_chain {n : ℕ} (hn : 1 ≤ n) :
    ∃! op : Chain n → Chain n → Chain n, IsS123 op :=
  ⟨sigmaOp, isS123_sigmaOp (Chain n), fun _ hop ↦ (isS123_chain_iff_eq_sigmaOp hn).mp hop⟩

/-- **Corollary 7.2 (i)** (`\label{cor:chain-collapse}`, line 631): for $n \ge 1$, there are
exactly $2^n$ operations on `Chain n` satisfying `(S1)` and `(S2)`. -/
theorem card_s12_chain {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {op : Chain n → Chain n → Chain n // IsS12 op} = 2 ^ n := by
  have hconst : (![n] : Fin 1 → ℕ) = Function.const (Fin 1) n := by
    funext i; rw [Fin.eq_zero i]; rfl
  let e : EffectAlgIso (SimplicialInterval (Function.const (Fin 1) n)) (Chain n) :=
    hconst ▸ simplicialIntervalSingletonIso n
  let eqv : {op : SimplicialInterval (Function.const (Fin 1) n) →
      SimplicialInterval (Function.const (Fin 1) n) →
      SimplicialInterval (Function.const (Fin 1) n) // IsS12 op} ≃
      {op : Chain n → Chain n → Chain n // IsS12 op} :=
    { toFun := fun op ↦ ⟨conjOp e op.1, (isS12_conjOp_iff e).mpr op.2⟩
      invFun := fun op ↦ ⟨conjOp e.symm op.1, (isS12_conjOp_iff e.symm).mpr op.2⟩
      left_inv := fun op ↦ Subtype.ext (conjOp_symm_conjOp e op.1)
      right_inv := fun op ↦ Subtype.ext (conjOp_symm_conjOp e.symm op.1) }
  have hhomog := card_s12_homog (r := 1) (by omega : 0 < n)
  rw [← Nat.card_congr eqv, hhomog]
  simp

/-- **Corollary 7.2 (iii)** (`\label{cor:chain-collapse}`, line 633): for $n \ge 2$, `Chain n`
admits no `(S1)`–`(S4)` operation. -/
theorem not_exists_isS1234_chain {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ op : Chain n → Chain n → Chain n, IsS1234 op := by
  rintro ⟨op, hop⟩
  let e := (simplicialIntervalSingletonIso n).symm
  have hop' : IsS1234 (conjOp e op) := (isS1234_conjOp_iff e).mpr hop
  have hu : ∀ i : Fin 1, 0 < (![n] : Fin 1 → ℕ) i := fun i ↦ by
    rw [Fin.eq_zero i]; simp; omega
  have hlo : (2 : ℕ∞) ≤ isotropicIndex (basisVec ![n] hu 0) := by
    rw [isotropicIndex_basisVec hu 0]
    change ((2 : ℕ) : ℕ∞) ≤ (n : ℕ∞)
    exact ENat.natCast_le_natCast.mpr hn
  have hhi : isotropicIndex (basisVec ![n] hu 0) < ⊤ := by
    rw [isotropicIndex_basisVec hu 0]
    exact ENat.natCast_lt_top n
  exact not_exists_isS1234_of_atom_isotropicIndex (isEffectAtom_basisVec hu 0) hlo hhi
    ⟨conjOp e op, hop'⟩

/-- **Corollary 7.2 (iv)** (`\label{cor:chain-collapse}`, line 634): for $n \ge 1$, `Chain n`
admits a Gudder–Greechie sequential product if and only if $n = 1$. -/
theorem exists_isSequentialProduct_chain_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ op : Chain n → Chain n → Chain n, IsSequentialProduct op) ↔ n = 1 := by
  constructor
  · rintro ⟨op, hop⟩
    by_contra hne
    exact not_exists_isS1234_chain (by omega : 2 ≤ n) ⟨op, isS1234_of_isSequentialProduct hop⟩
  · rintro rfl
    have hB_simp : IsBooleanEffectAlgebra (SimplicialInterval ![1]) :=
      (isBooleanEffectAlgebra_simplicialInterval_iff ![1]).mpr fun i ↦ by
        rw [Fin.eq_zero i]; simp
    have hB : IsBooleanEffectAlgebra (Chain 1) :=
      (simplicialIntervalSingletonIso 1).isBooleanEffectAlgebra_iff.mp hB_simp
    exact hB.exists_isSequentialProduct

/-- **Corollary 7.2 (Complete rank-one chain collapse)** (`\label{cor:chain-collapse}`,
`finite_mv_sequential_article_novelty.tex:628–636`): for every $n \ge 1$, on `Chain n`:
(i) `# {op // IsS12 op} = 2^n`;
(ii) `sigmaOp` is the unique `(S1)`–`(S3)` operation;
(iii) for $n \ge 2$, no `(S1)`–`(S4)` operation exists;
(iv) `Chain n` admits a sequential product iff $n = 1$. -/
theorem chain_collapse {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {op : Chain n → Chain n → Chain n // IsS12 op} = 2 ^ n ∧
    (IsS123 (sigmaOp (E := Chain n)) ∧
      ∀ op : Chain n → Chain n → Chain n, IsS123 op → op = sigmaOp) ∧
    (2 ≤ n → ¬ ∃ op : Chain n → Chain n → Chain n, IsS1234 op) ∧
    ((∃ op : Chain n → Chain n → Chain n, IsSequentialProduct op) ↔ n = 1) :=
  ⟨card_s12_chain hn,
   ⟨isS123_sigmaOp (Chain n), fun _ hop ↦ (isS123_chain_iff_eq_sigmaOp hn).mp hop⟩,
   not_exists_isS1234_chain,
   exists_isSequentialProduct_chain_iff hn⟩

end RankOneChains

end Papers.arxiv_2604_03324
