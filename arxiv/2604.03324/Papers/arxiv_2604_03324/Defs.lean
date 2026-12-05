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

public import PaperLib.Algebra.Order.EffectAlgebra.MVEffect

/-!
# Truncated Gudder–Greechie Axioms, Simplicial Atoms, Universal `(S1)`–`(S3)` Model, and Right Unit

This module formalizes Sections 2 and 3 of `arXiv:2604.03324v1`
(`finite_mv_sequential_article_novelty.tex`, lines 89–212):

1. Additive maps between effect algebras (`IsEffectAdditive`), sequential independence
   (`SeqComm`, written $a \mid b$), the five Gudder–Greechie axioms `(S1)`–`(S5)` (`IsS1`, `IsS2`,
   `IsS3`, `IsS4`, `IsS5`), the initial-segment packages `IsS12`, `IsS123`, `IsS1234`, their
   equivalence with `EffectAlgebra.IsSequentialProduct`, and transport across `EffectAlgIso`.
2. Standard basis vectors $e_1, \dots, e_r$ in the simplicial interval $E_{\mathbf{u}}$ and
   `\label{lem:atoms-in-Eu}` characterizing the atoms of $E_{\mathbf{u}}$ and their isotropic
   indices $\mathrm{ord}(e_i) = u_i$.
3. The universal `(S1)`–`(S3)` operation $\sigma_E$.
4. Derivation of the right-unit law $a \circ 1 = a$ from `(S1)`–`(S4)` alone.

## Main declarations

- `Papers.arxiv_2604_03324.IsEffectAdditive`, `Papers.arxiv_2604_03324.SeqComm`,
  `Papers.arxiv_2604_03324.IsS1`, `Papers.arxiv_2604_03324.IsS2`,
  `Papers.arxiv_2604_03324.IsS3`, `Papers.arxiv_2604_03324.IsS4`,
  `Papers.arxiv_2604_03324.IsS5`, `Papers.arxiv_2604_03324.IsS12`,
  `Papers.arxiv_2604_03324.IsS123`, `Papers.arxiv_2604_03324.IsS1234`.
- `Papers.arxiv_2604_03324.basisVec`,
  `Papers.arxiv_2604_03324.isEffectAtom_simplicialInterval_iff`,
  `Papers.arxiv_2604_03324.isotropicIndex_basisVec`,
  `Papers.arxiv_2604_03324.atoms_and_isotropicIndex_simplicialInterval`.
- `Papers.arxiv_2604_03324.sigmaOp`, `Papers.arxiv_2604_03324.isS123_sigmaOp`,
  `Papers.arxiv_2604_03324.exists_isS123`.
- `Papers.arxiv_2604_03324.right_unit_of_isS1234`.

## Source correspondence

- `finite_mv_sequential_article_novelty.tex:106–120` (Gudder–Greechie axioms `(S1)`–`(S5)`):
  `IsEffectAdditive`, `SeqComm`, `IsS1`–`IsS5`, `IsS12`, `IsS123`, `IsS1234`,
  `isSequentialProduct_iff_isS1_to_isS5`.
- `\label{lem:atoms-in-Eu}` (`finite_mv_sequential_article_novelty.tex:136–138`):
  `basisVec`, `isEffectAtom_simplicialInterval_iff`, `isotropicIndex_basisVec`,
  `natIsotropicIndex_basisVec`, `atoms_and_isotropicIndex_simplicialInterval`.
- `\label{prop:sigma-general}`, `\label{rem:s3-never-fatal}`
  (`finite_mv_sequential_article_novelty.tex:151–173`): `sigmaOp`, `isS123_sigmaOp`,
  `exists_isS123`.
- `\label{thm:right-unit}` (`finite_mv_sequential_article_novelty.tex:177–184`):
  `right_unit_of_isS1234`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03324

open PaperLib
open EffectAlgebra

/-! ### 1. Additive Maps and Truncated Gudder–Greechie Axioms `(S1)`–`(S5)` -/

section Axioms

/-- A map `L : E₁ → E₂` between effect algebras is *additive* if whenever `x ⊕ y = z` is defined in
`E₁`, `L x ⊕ L y` is defined in `E₂` and equals `L z`. -/
def IsEffectAdditive {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂] (L : E₁ → E₂) : Prop :=
  ∀ ⦃x y z : E₁⦄, padd x y = some z → padd (L x) (L y) = some (L z)

/-- Definitional unfolding of `IsEffectAdditive`. -/
theorem isEffectAdditive_def {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂] (L : E₁ → E₂) :
    IsEffectAdditive L ↔ ∀ ⦃x y z : E₁⦄, padd x y = some z → padd (L x) (L y) = some (L z) := by
  rfl

/-- Characterization of `IsEffectAdditive` via `Orthogonal` and `oadd`. -/
theorem isEffectAdditive_iff_orthogonal {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    {L : E₁ → E₂} :
    IsEffectAdditive L ↔
      ∀ x y : E₁, Orthogonal x y → Orthogonal (L x) (L y) ∧ L (oadd x y) = oadd (L x) (L y) := by
  rw [isEffectAdditive_def]
  constructor
  · intro h x y hxy
    have hp := h (padd_eq_some_oadd hxy)
    exact ⟨orthogonal_of_padd_eq_some hp, (oadd_eq_of_padd_eq_some hp).symm⟩
  · intro h x y z hxyz
    have hxy : Orthogonal x y := orthogonal_of_padd_eq_some hxyz
    have hz : oadd x y = z := oadd_eq_of_padd_eq_some hxyz
    obtain ⟨horth, hoadd⟩ := h x y hxy
    rw [← hz, hoadd]
    exact padd_eq_some_oadd horth

/-- Every additive map between effect algebras sends `0` to `0`. -/
theorem IsEffectAdditive.map_zero {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    {L : E₁ → E₂} (hL : IsEffectAdditive L) : L 0 = 0 := by
  have h00 : padd (L 0) (L 0) = some (L 0) := hL (padd_zero (0 : E₁))
  exact eq_of_padd_eq_left h00 (padd_zero (L 0))

/-- Every additive map between effect algebras is monotone (`x ≤ y → L x ≤ L y`). -/
theorem IsEffectAdditive.mono {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    {L : E₁ → E₂} (hL : IsEffectAdditive L) {x y : E₁} (hxy : x ≤ y) : L x ≤ L y := by
  obtain ⟨c, hc⟩ := exists_padd_of_le hxy
  exact le_of_padd_eq_some (hL hc)

/-- Every additive map commutes with defined iterated orthogonal sums `paddNSMul`. -/
theorem IsEffectAdditive.map_paddNSMul {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    {L : E₁ → E₂} (hL : IsEffectAdditive L) :
    ∀ {n : ℕ} {x y : E₁}, paddNSMul n x = some y → paddNSMul n (L x) = some (L y)
  | 0, _, y, hy => by
    rw [paddNSMul_zero, Option.some.injEq] at hy
    subst hy
    simp [hL.map_zero]
  | n + 1, x, y, hy => by
    rw [paddNSMul_succ] at hy ⊢
    rcases hn : paddNSMul n x with _ | z
    · rw [hn] at hy; cases hy
    · rw [hn, Option.bind_some] at hy
      rw [hL.map_paddNSMul hn, Option.bind_some]
      exact hL hy

/-- Sequential independence (commutativity) `SeqComm op a b` ($a \mid b$): `op a b = op b a`. -/
def SeqComm {E : Type*} (op : E → E → E) (a b : E) : Prop :=
  op a b = op b a

/-- Evaluation of `SeqComm`. -/
@[simp]
theorem seqComm_iff {E : Type*} {op : E → E → E} {a b : E} :
    SeqComm op a b ↔ op a b = op b a := by
  rfl

/-- Symmetry of `SeqComm`. -/
theorem SeqComm.symm {E : Type*} {op : E → E → E} {a b : E} (h : SeqComm op a b) :
    SeqComm op b a :=
  Eq.symm h

/-- Gudder–Greechie axiom `(S1)`: every left translation `b ↦ op a b` is additive. -/
def IsS1 {E : Type*} [EffectAlgebra E] (op : E → E → E) : Prop :=
  ∀ a : E, IsEffectAdditive (op a)

/-- Characterization of `IsS1` via `IsEffectAdditive`. -/
theorem isS1_iff {E : Type*} [EffectAlgebra E] {op : E → E → E} :
    IsS1 op ↔ ∀ a : E, IsEffectAdditive (op a) := by
  rfl

/-- Explicit `padd` characterization of `IsS1`. -/
theorem isS1_iff_padd {E : Type*} [EffectAlgebra E] {op : E → E → E} :
    IsS1 op ↔ ∀ a b c d : E, padd b c = some d → padd (op a b) (op a c) = some (op a d) := by
  rfl

/-- Gudder–Greechie axiom `(S2)`: left unit law `op 1 a = a`. -/
def IsS2 {E : Type*} [EffectAlgebra E] (op : E → E → E) : Prop :=
  ∀ a : E, op 1 a = a

/-- Characterization of `IsS2`. -/
theorem isS2_iff {E : Type*} [EffectAlgebra E] {op : E → E → E} :
    IsS2 op ↔ ∀ a : E, op 1 a = a := by
  rfl

/-- Gudder–Greechie axiom `(S3)`: zero-product commutativity `op a b = 0 → op a b = op b a`. -/
def IsS3 {E : Type*} [EffectAlgebra E] (op : E → E → E) : Prop :=
  ∀ a b : E, op a b = 0 → op a b = op b a

/-- Characterization of `IsS3`. -/
theorem isS3_iff {E : Type*} [EffectAlgebra E] {op : E → E → E} :
    IsS3 op ↔ ∀ a b : E, op a b = 0 → op a b = op b a := by
  rfl

/-- Equivalent zero-symmetry formulation of `(S3)`: `op a b = 0 → op b a = 0`. -/
theorem isS3_iff_eq_zero {E : Type*} [EffectAlgebra E] {op : E → E → E} :
    IsS3 op ↔ ∀ a b : E, op a b = 0 → op b a = 0 :=
  ⟨fun h a b hab ↦ (h a b hab).symm.trans hab, fun h a b hab ↦ hab.trans (h a b hab).symm⟩

/-- Gudder–Greechie axiom `(S4)`: if `a ∣ b`, then `a ∣ b'` and `op a (op b c) = op (op a b) c`. -/
def IsS4 {E : Type*} [EffectAlgebra E] (op : E → E → E) : Prop :=
  ∀ a b : E, SeqComm op a b →
    SeqComm op a (orthCompl b) ∧ ∀ c : E, op a (op b c) = op (op a b) c

/-- Characterization of `IsS4`. -/
theorem isS4_iff {E : Type*} [EffectAlgebra E] {op : E → E → E} :
    IsS4 op ↔ ∀ a b : E, SeqComm op a b →
      SeqComm op a (orthCompl b) ∧ ∀ c : E, op a (op b c) = op (op a b) c := by
  rfl

/-- Gudder–Greechie axiom `(S5)`: if `c ∣ a` and `c ∣ b`, then `c ∣ (op a b)` and `c ∣ (a ⊕ b)`
whenever `a ⊥ b`. -/
def IsS5 {E : Type*} [EffectAlgebra E] (op : E → E → E) : Prop :=
  ∀ a b c : E, SeqComm op c a → SeqComm op c b →
    SeqComm op c (op a b) ∧ (Orthogonal a b → SeqComm op c (oadd a b))

/-- Characterization of `IsS5`. -/
theorem isS5_iff {E : Type*} [EffectAlgebra E] {op : E → E → E} :
    IsS5 op ↔ ∀ a b c : E, SeqComm op c a → SeqComm op c b →
      SeqComm op c (op a b) ∧ (Orthogonal a b → SeqComm op c (oadd a b)) := by
  rfl

/-- Initial-segment axiom package `(S1)`–`(S2)`. -/
def IsS12 {E : Type*} [EffectAlgebra E] (op : E → E → E) : Prop :=
  IsS1 op ∧ IsS2 op

/-- Characterization of `IsS12`. -/
theorem isS12_iff {E : Type*} [EffectAlgebra E] {op : E → E → E} :
    IsS12 op ↔ IsS1 op ∧ IsS2 op := by
  rfl

/-- Initial-segment axiom package `(S1)`–`(S3)`. -/
def IsS123 {E : Type*} [EffectAlgebra E] (op : E → E → E) : Prop :=
  IsS1 op ∧ IsS2 op ∧ IsS3 op

/-- Characterization of `IsS123`. -/
theorem isS123_iff {E : Type*} [EffectAlgebra E] {op : E → E → E} :
    IsS123 op ↔ IsS1 op ∧ IsS2 op ∧ IsS3 op := by
  rfl

/-- Initial-segment axiom package `(S1)`–`(S4)`. -/
def IsS1234 {E : Type*} [EffectAlgebra E] (op : E → E → E) : Prop :=
  IsS1 op ∧ IsS2 op ∧ IsS3 op ∧ IsS4 op

/-- Characterization of `IsS1234`. -/
theorem isS1234_iff {E : Type*} [EffectAlgebra E] {op : E → E → E} :
    IsS1234 op ↔ IsS1 op ∧ IsS2 op ∧ IsS3 op ∧ IsS4 op := by
  rfl

/-- An `(S1)`–`(S4)` operation is in particular an `(S1)`–`(S3)` operation. -/
theorem IsS1234.toIsS123 {E : Type*} [EffectAlgebra E] {op : E → E → E} (h : IsS1234 op) :
    IsS123 op :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Agreement between `EffectAlgebra.IsSequentialProduct` and the five axioms `(S1)`–`(S5)`. -/
theorem isSequentialProduct_iff_isS1_to_isS5 {E : Type*} [EffectAlgebra E] {op : E → E → E} :
    IsSequentialProduct op ↔ IsS1 op ∧ IsS2 op ∧ IsS3 op ∧ IsS4 op ∧ IsS5 op := by
  rw [isSequentialProduct_def, isS1_iff_padd, isS2_iff, isS3_iff, isS4_iff, isS5_iff]
  simp only [seqComm_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun a ↦ forall_congr' fun b ↦
    forall_congr' fun c ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h hab
    exact h (oadd a b) (padd_eq_some_oadd hab)
  · intro h d hd
    have hab : Orthogonal a b := orthogonal_of_padd_eq_some hd
    have hd_eq : oadd a b = d := oadd_eq_of_padd_eq_some hd
    exact hd_eq ▸ h hab

/-- Every Gudder–Greechie sequential product satisfies `(S1)`–`(S4)`. -/
theorem isS1234_of_isSequentialProduct {E : Type*} [EffectAlgebra E] {op : E → E → E}
    (h : IsSequentialProduct op) : IsS1234 op := by
  obtain ⟨h1, h2, h3, h4, _⟩ := isSequentialProduct_iff_isS1_to_isS5.mp h
  exact ⟨h1, h2, h3, h4⟩

/-- Pushforward of a binary operation along an effect algebra isomorphism `e : E₁ ≃ E₂`. -/
def conjOp {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) (op : E₁ → E₁ → E₁) (x y : E₂) : E₂ :=
  e (op (e.symm x) (e.symm y))

@[simp]
theorem conjOp_apply {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) (op : E₁ → E₁ → E₁) (x y : E₂) :
    conjOp e op x y = e (op (e.symm x) (e.symm y)) := by
  rfl

@[simp]
theorem conjOp_symm_conjOp {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) (op : E₁ → E₁ → E₁) :
    conjOp e.symm (conjOp e op) = op := by
  funext x y
  change e.symm (e (op (e.symm (e x)) (e.symm (e y)))) = op x y
  simp

/-- Bijection between binary operations on isomorphic effect algebras. -/
def conjOpEquiv {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) : (E₁ → E₁ → E₁) ≃ (E₂ → E₂ → E₂) where
  toFun := conjOp e
  invFun := conjOp e.symm
  left_inv := conjOp_symm_conjOp e
  right_inv op := by
    funext x y
    change e (e.symm (op (e (e.symm x)) (e (e.symm y)))) = op x y
    simp

private lemma isS1_conjOp {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) {op : E₁ → E₁ → E₁} (h : IsS1 op) : IsS1 (conjOp e op) := by
  intro a x y z hxyz
  have h' : padd (e.symm x) (e.symm y) = some (e.symm z) := e.symm.toHom.map_padd hxyz
  simpa [conjOp] using e.toHom.map_padd (h (e.symm a) h')

@[simp]
theorem isS1_conjOp_iff {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) {op : E₁ → E₁ → E₁} :
    IsS1 (conjOp e op) ↔ IsS1 op :=
  ⟨fun h ↦ conjOp_symm_conjOp e op ▸ isS1_conjOp e.symm h, isS1_conjOp e⟩

private lemma isS2_conjOp {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) {op : E₁ → E₁ → E₁} (h : IsS2 op) : IsS2 (conjOp e op) := by
  intro a
  simp [conjOp, e.symm.map_one, h (e.symm a)]

@[simp]
theorem isS2_conjOp_iff {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) {op : E₁ → E₁ → E₁} :
    IsS2 (conjOp e op) ↔ IsS2 op :=
  ⟨fun h ↦ conjOp_symm_conjOp e op ▸ isS2_conjOp e.symm h, isS2_conjOp e⟩

private lemma isS3_conjOp {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) {op : E₁ → E₁ → E₁} (h : IsS3 op) : IsS3 (conjOp e op) := by
  rw [isS3_iff_eq_zero] at h ⊢
  intro a b hab
  have hab' : op (e.symm a) (e.symm b) = 0 :=
    e.toEquiv.injective (hab.trans e.map_zero.symm)
  simp [conjOp, h _ _ hab']

@[simp]
theorem isS3_conjOp_iff {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) {op : E₁ → E₁ → E₁} :
    IsS3 (conjOp e op) ↔ IsS3 op :=
  ⟨fun h ↦ conjOp_symm_conjOp e op ▸ isS3_conjOp e.symm h, isS3_conjOp e⟩

private lemma isS4_conjOp {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) {op : E₁ → E₁ → E₁} (h : IsS4 op) : IsS4 (conjOp e op) := by
  intro a b hab
  have hab' : SeqComm op (e.symm a) (e.symm b) :=
    e.toEquiv.injective (by simpa [SeqComm, conjOp] using hab)
  obtain ⟨hcompl, hassoc⟩ := h (e.symm a) (e.symm b) hab'
  refine ⟨?_, fun c ↦ ?_⟩
  · simp [SeqComm, conjOp, e.symm.map_orthCompl, seqComm_iff.mp hcompl]
  · simp [conjOp, hassoc (e.symm c)]

@[simp]
theorem isS4_conjOp_iff {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) {op : E₁ → E₁ → E₁} :
    IsS4 (conjOp e op) ↔ IsS4 op :=
  ⟨fun h ↦ conjOp_symm_conjOp e op ▸ isS4_conjOp e.symm h, isS4_conjOp e⟩

@[simp]
theorem isS12_conjOp_iff {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) {op : E₁ → E₁ → E₁} :
    IsS12 (conjOp e op) ↔ IsS12 op := by
  rw [isS12_iff, isS12_iff, isS1_conjOp_iff, isS2_conjOp_iff]

@[simp]
theorem isS123_conjOp_iff {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) {op : E₁ → E₁ → E₁} :
    IsS123 (conjOp e op) ↔ IsS123 op := by
  rw [isS123_iff, isS123_iff, isS1_conjOp_iff, isS2_conjOp_iff, isS3_conjOp_iff]

@[simp]
theorem isS1234_conjOp_iff {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (e : EffectAlgIso E₁ E₂) {op : E₁ → E₁ → E₁} :
    IsS1234 (conjOp e op) ↔ IsS1234 op := by
  rw [isS1234_iff, isS1234_iff, isS1_conjOp_iff, isS2_conjOp_iff, isS3_conjOp_iff,
    isS4_conjOp_iff]

end Axioms

/-! ### 2. Atoms and Isotropic Indices in $E_{\mathbf{u}}$ (Lemma 2.1) -/

section SimplicialAtoms

/-- The $i$th standard basis vector $e_i \in E_{\mathbf{u}}$ for
$\mathbf{u} \in \mathbb{N}_{>0}^r$. -/
def basisVec {r : ℕ} (u : Fin r → ℕ) (hu : ∀ i : Fin r, 0 < u i) (i : Fin r) :
    SimplicialInterval u where
  toFun := Pi.single i 1
  le_bound j := by
    by_cases hj : j = i
    · subst hj; simp only [Pi.single_eq_same]; exact hu j
    · simp [hj]

@[simp]
theorem basisVec_apply {r : ℕ} (u : Fin r → ℕ) (hu : ∀ i : Fin r, 0 < u i) (i j : Fin r) :
    basisVec u hu i j = (Pi.single i 1 : Fin r → ℕ) j := by
  rfl

/-- Distinct indices yield distinct basis vectors in $E_{\mathbf{u}}$. -/
theorem basisVec_injective {r : ℕ} {u : Fin r → ℕ} (hu : ∀ i : Fin r, 0 < u i) :
    Function.Injective (basisVec u hu) := by
  intro i j hij
  by_contra hne
  have h1 := congrArg (fun x : SimplicialInterval u ↦ x i) hij
  simp [Ne.symm hne] at h1

/-- Every standard basis vector $e_i$ is an atom of $E_{\mathbf{u}}$. -/
theorem isEffectAtom_basisVec {r : ℕ} {u : Fin r → ℕ} (hu : ∀ i : Fin r, 0 < u i) (i : Fin r) :
    IsEffectAtom (basisVec u hu i) := by
  rw [isEffectAtom_iff]
  refine ⟨?_, fun x hle ↦ ?_⟩
  · intro h0
    have h1 := congrArg (fun y : SimplicialInterval u ↦ y i) h0
    simp at h1
  · have hxi : x i ≤ 1 := by simpa using SimplicialInterval.le_iff_forall.mp hle i
    have hxj : ∀ j : Fin r, j ≠ i → x j = 0 := by
      intro j hj
      have := SimplicialInterval.le_iff_forall.mp hle j
      simpa [hj] using this
    rcases (by omega : x i = 0 ∨ x i = 1) with hi0 | hi1
    · left
      ext j
      by_cases hj : j = i
      · subst hj; simpa using hi0
      · simpa using hxj j hj
    · right
      ext j
      by_cases hj : j = i
      · subst hj; simp [hi1]
      · simp [hj, hxj j hj]

/-- **Lemma 2.1 (atom part)**: in $E_{\mathbf{u}}$ with
$\mathbf{u} \in \mathbb{N}_{>0}^r$, the atoms are precisely $e_1, \dots, e_r$. -/
theorem isEffectAtom_simplicialInterval_iff {r : ℕ} {u : Fin r → ℕ} (hu : ∀ i : Fin r, 0 < u i)
    {x : SimplicialInterval u} :
    IsEffectAtom x ↔ ∃ i : Fin r, x = basisVec u hu i := by
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ isEffectAtom_basisVec hu i⟩
  obtain ⟨hx0, hmin⟩ := isEffectAtom_iff.mp hx
  have hex : ∃ i : Fin r, 0 < x i := by
    by_contra hall
    push Not at hall
    apply hx0
    ext j
    have := hall j
    simp only [SimplicialInterval.zero_apply]
    omega
  obtain ⟨i, hi⟩ := hex
  have hle : basisVec u hu i ≤ x := by
    rw [SimplicialInterval.le_iff_forall]
    intro j
    by_cases hj : j = i
    · subst hj; simp only [basisVec_apply, Pi.single_eq_same]; exact hi
    · simp [hj]
  rcases hmin (basisVec u hu i) hle with hb0 | hbx
  · exfalso
    exact (isEffectAtom_iff.mp (isEffectAtom_basisVec hu i)).1 hb0
  · exact ⟨i, hbx.symm⟩

/-- **Lemma 2.1 (isotropic index part)**: in $E_{\mathbf{u}}$ with
$\mathbf{u} \in \mathbb{N}_{>0}^r$, $\mathrm{ord}(e_i) = u_i$ for every $i$. -/
@[simp]
theorem isotropicIndex_basisVec {r : ℕ} {u : Fin r → ℕ} (hu : ∀ i : Fin r, 0 < u i) (i : Fin r) :
    isotropicIndex (basisVec u hu i) = (u i : ℕ∞) := by
  rw [isotropicIndex_eq_coe_iff]
  refine ⟨?_, ?_⟩
  · rw [Option.isSome_iff_exists]
    refine ⟨⟨Pi.single i (u i), fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]⟩, ?_⟩
    rw [SimplicialInterval.paddNSMul_eq_some_iff]
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · rw [← Option.not_isSome_iff_eq_none, Option.isSome_iff_exists]
    rintro ⟨y, hy⟩
    have hi := (SimplicialInterval.paddNSMul_eq_some_iff.mp hy) i
    simp only [basisVec_apply, Pi.single_eq_same, mul_one] at hi
    have hbound := y.apply_le_bound i
    omega

/-- Natural-number isotropic index of $e_i$ in $E_{\mathbf{u}}$. -/
@[simp]
theorem natIsotropicIndex_basisVec {r : ℕ} {u : Fin r → ℕ} (hu : ∀ i : Fin r, 0 < u i)
    (i : Fin r) :
    natIsotropicIndex (basisVec u hu i) = u i := by
  have hne : basisVec u hu i ≠ 0 := (isEffectAtom_iff.mp (isEffectAtom_basisVec hu i)).1
  have hcoe := coe_natIsotropicIndex hne
  rw [isotropicIndex_basisVec hu i] at hcoe
  exact ENat.natCast_inj.mp hcoe

/-- **Lemma 2.1** (`\label{lem:atoms-in-Eu}`, `finite_mv_sequential_article_novelty.tex:136–138`):
in $E_{\mathbf{u}}$ ($\mathbf{u} \in \mathbb{N}_{>0}^r$), the atoms are exactly $e_1, \dots, e_r$,
and $\mathrm{ord}(e_i) = u_i$ for every $i$. -/
theorem atoms_and_isotropicIndex_simplicialInterval {r : ℕ} (u : Fin r → ℕ)
    (hu : ∀ i : Fin r, 0 < u i) :
    ({x : SimplicialInterval u | IsEffectAtom x} = Set.range (basisVec u hu)) ∧
      ∀ i : Fin r, isotropicIndex (basisVec u hu i) = (u i : ℕ∞) := by
  refine ⟨Set.ext fun x ↦ ?_, isotropicIndex_basisVec hu⟩
  simp only [Set.mem_ofPred_eq, Set.mem_range, isEffectAtom_simplicialInterval_iff hu, eq_comm]

end SimplicialAtoms

/-! ### 3. Universal `(S1)`–`(S3)` Operation $\sigma_E$ and Right-Unit Theorem (Section 3) -/

section UniversalAndRightUnit

/-- The universal `(S1)`–`(S3)` binary operation $\sigma_E(a, b) = 0$ if $a = 0$ and $b$ if
$a \neq 0$ (`\label{eq:sigma-general}`, `finite_mv_sequential_article_novelty.tex:153–159`). -/
noncomputable def sigmaOp {E : Type*} [EffectAlgebra E] (a b : E) : E :=
  @ite E (a = 0) (Classical.propDecidable _) 0 b

/-- Evaluation of `sigmaOp`. -/
theorem sigmaOp_apply {E : Type*} [EffectAlgebra E] (a b : E) :
    sigmaOp a b = @ite E (a = 0) (Classical.propDecidable _) 0 b := by
  rfl

@[simp]
theorem sigmaOp_zero_left {E : Type*} [EffectAlgebra E] (b : E) : sigmaOp (0 : E) b = 0 := by
  rw [sigmaOp_apply]
  split_ifs with h
  · rfl
  · exact absurd rfl h

@[simp]
theorem sigmaOp_of_ne_zero {E : Type*} [EffectAlgebra E] {a : E} (ha : a ≠ 0) (b : E) :
    sigmaOp a b = b := by
  rw [sigmaOp_apply]
  split_ifs with h
  · exact absurd h ha
  · rfl

@[simp]
theorem sigmaOp_zero_right {E : Type*} [EffectAlgebra E] (a : E) : sigmaOp a (0 : E) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp
  · simp [ha]

/-- **Proposition 3.1** (`\label{prop:sigma-general}`,
`finite_mv_sequential_article_novelty.tex:151–161`): for every effect algebra $E$, the binary
operation $\sigma_E$ satisfies `(S1)`, `(S2)`, and `(S3)`. -/
theorem isS123_sigmaOp (E : Type*) [EffectAlgebra E] : IsS123 (sigmaOp (E := E)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d hbcd
    by_cases ha : a = 0
    · subst ha
      simp only [sigmaOp_zero_left]
      exact padd_zero 0
    · simpa [sigmaOp_of_ne_zero ha] using hbcd
  · intro b
    by_cases h10 : (1 : E) = 0
    · have hb0 : b = 0 := EffectAlgebra.le_zero_iff.mp (h10 ▸ le_one b)
      subst hb0
      simp
    · exact sigmaOp_of_ne_zero h10 b
  · rw [isS3_iff_eq_zero]
    intro a b hab
    by_cases ha : a = 0
    · subst ha; simp
    · rw [sigmaOp_of_ne_zero ha] at hab
      subst hab; simp

/-- **Remark 3.2** (`\label{rem:s3-never-fatal}`,
`finite_mv_sequential_article_novelty.tex:171–173`): every effect algebra admits an `(S1)`–`(S3)`
operation. -/
theorem exists_isS123 (E : Type*) [EffectAlgebra E] : ∃ op : E → E → E, IsS123 op :=
  ⟨sigmaOp, isS123_sigmaOp E⟩

/-- Under `(S1)`, `op a 0 = 0` for all `a : E`. -/
theorem IsS1.op_zero_right {E : Type*} [EffectAlgebra E] {op : E → E → E} (h1 : IsS1 op) (a : E) :
    op a 0 = 0 :=
  (h1 a).map_zero

/-- Under `(S1)`–`(S3)`, `op 0 b = 0` for all `b : E`
(`finite_mv_sequential_article_novelty.tex:193–201`). -/
theorem IsS123.zero_op_right {E : Type*} [EffectAlgebra E] {op : E → E → E} (h : IsS123 op)
    (b : E) : op 0 b = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have h10 : op 1 0 = 0 := h2 0
  have h01 : op 0 1 = 0 := isS3_iff_eq_zero.mp h3 1 0 h10
  have hsum : padd (op 0 b) (op 0 (orthCompl b)) = some 0 := by
    have hstep := h1 0 (padd_orthCompl b)
    rwa [h01] at hstep
  exact EffectAlgebra.le_zero_iff.mp (le_of_padd_eq_some hsum)

/-- Under `(S1)`–`(S3)`, every element `a : E` commutes sequentially with `0`. -/
theorem IsS123.seqComm_zero {E : Type*} [EffectAlgebra E] {op : E → E → E} (h : IsS123 op)
    (a : E) : SeqComm op a 0 := by
  rw [seqComm_iff, h.1.op_zero_right a, h.zero_op_right a]

/-- Under `(S1)`–`(S4)`, every element `a : E` commutes sequentially with `1`. -/
theorem IsS1234.seqComm_one {E : Type*} [EffectAlgebra E] {op : E → E → E} (h : IsS1234 op)
    (a : E) : SeqComm op a 1 := by
  have h0 : SeqComm op a 0 := h.toIsS123.seqComm_zero a
  have h0c : SeqComm op a (orthCompl 0) := (h.2.2.2 a 0 h0).1
  rwa [orthCompl_zero] at h0c

/-- **Theorem 3.3 (Right unit from `(S1)`–`(S4)`)** (`\label{thm:right-unit}`,
`finite_mv_sequential_article_novelty.tex:177–184`): for every `(S1)`–`(S4)` operation $\circ$ on
an effect algebra $E$, $a \circ 1 = a$ for all $a \in E$. -/
theorem right_unit_of_isS1234 {E : Type*} [EffectAlgebra E] {op : E → E → E}
    (h : IsS1234 op) (a : E) : op a 1 = a := by
  rw [seqComm_iff.mp (h.seqComm_one a), h.2.1 a]

end UniversalAndRightUnit

end Papers.arxiv_2604_03324
