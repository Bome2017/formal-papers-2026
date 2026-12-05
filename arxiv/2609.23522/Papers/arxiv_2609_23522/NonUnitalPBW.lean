module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangqiuyu Jiang, Chuangchuang Kang,
   Jiafeng Lü, "Universal Enveloping Algebras of Hom-Lie Algebras with α-Derivations",
   arXiv:2609.23522, https://arxiv.org/abs/2609.23522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23522.NonUnitalEnveloping
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Injective
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading

import Mathlib.Tactic.Abel

/-!
# Nonunital Algebra Filtrations and the Classical PBW Theorem

Nonunital algebra filtrations (`NonUnitalAlgebraFiltration`), their associated graded nonunital
algebras (`AssociatedGradedNonUnital`), invariance of associated graded algebras under filtered
nonunital algebra equivalences (`associatedGradedNonUnitalCongr`), the PBW filtration on the
classical nonunital universal enveloping algebra $\mathcal{U}^+(L)$, the positive symmetric
algebra $S^+(L) = \bigoplus_{p \ge 1} S^p(L)$, and the classical Poincaré–Birkhoff–Witt theorem
for both $\mathcal{U}(L)$ and $\mathcal{U}^+(L)$ when $L$ is free over $R$.

## Main declarations

- `Papers.arxiv_2609_23522.NonUnitalAlgebraFiltration`,
  `Papers.arxiv_2609_23522.NonUnitalGradedPiece`,
  `Papers.arxiv_2609_23522.AssociatedGradedNonUnital`,
  `Papers.arxiv_2609_23522.associatedGradedNonUnitalCongr`: nonunital algebra filtrations,
  associated graded nonunital algebras, and functorial equivalence under filtered nonunital
  algebra equivalences.
- `Papers.arxiv_2609_23522.filtrationPosSubmodule`,
  `Papers.arxiv_2609_23522.filtrationPos`: the PBW filtration on $\mathcal{U}^+(L)$ with
  `filtrationPos 0 = ⊥` and `filtrationPos p` ($p \ge 1$) spanned by products of $1 \le q \le p$
  generators $\iota_0(x_1) \cdots \iota_0(x_q)$.
- `Papers.arxiv_2609_23522.SymmetricAlgebraPos`,
  `Papers.arxiv_2609_23522.symmetricAlgebraPosGradedEquiv`: the positive symmetric algebra
  $S^+(L) \subseteq S(L)$ and its graded direct-sum identification $\bigoplus_{p \ge 1} S^p(L)$.
- `Papers.arxiv_2609_23522.pbw_ι_injective`, `Papers.arxiv_2609_23522.ιPos_injective`,
  `Papers.arxiv_2609_23522.pbw_sym_equiv_gr`, `Papers.arxiv_2609_23522.pbw_basis_unital`,
  `Papers.arxiv_2609_23522.pbwGradedPosEquiv`, `Papers.arxiv_2609_23522.pbwBasisPos`:
  full classical Poincaré–Birkhoff–Witt theorem for $\mathcal{U}(L)$ and $\mathcal{U}^+(L)$
  over a commutative ring $R$ when `[Module.Free R L]`.

## Source correspondence

- `UEHom.tex`:
  - Section 4.3, lines 1936–1982, Lemma (`\label{thm:pbw-lie}`, lines 1946–1965) —
    `NonUnitalAlgebraFiltration`, `AssociatedGradedNonUnital`,
    `associatedGradedNonUnitalCongr`, `filtrationPos`, `SymmetricAlgebraPos`,
    `pbw_ι_injective`, `ιPos_injective`, `pbw_sym_equiv_gr`, `pbw_basis_unital`,
    `pbwGradedPosEquiv`, `pbwBasisPos`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum Pointwise NonUnitalAlgEquiv

namespace Papers.arxiv_2609_23522

universe u v w

/-! ### 5. Nonunital Algebra Filtrations and Associated Graded Nonunital Algebras -/

/-- Increasing exhaustive `ℕ`-indexed filtration $(F_p)_{p \ge 0}$ of a nonunital associative
`R`-algebra `B` with $F_0 = \bot$ and $F_p \cdot F_q \subseteq F_{p + q}$. -/
structure NonUnitalAlgebraFiltration (R : Type*) (B : Type*) [CommRing R] [NonUnitalRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] where
  /-- Filtration submodules $F_p \subseteq B$. -/
  step : ℕ → Submodule R B
  /-- Trivial degree-zero step $F_0 = \bot$. -/
  step_zero : step 0 = ⊥
  /-- Monotonicity $p \le q \implies F_p \le F_q$. -/
  mono : Monotone step
  /-- Exhaustivity $\bigsqcup_{p \in \mathbb{N}} F_p = \top$. -/
  exhaustive : ⨆ p : ℕ, step p = ⊤
  /-- Submultiplicativity $x \in F_p, y \in F_q \implies x y \in F_{p + q}$. -/
  mul_mem : ∀ {p q : ℕ} {x y : B}, x ∈ step p → y ∈ step q → x * y ∈ step (p + q)

section AssociatedGradedNonUnital

variable {R : Type*} {B : Type*} [CommRing R] [NonUnitalRing B]
  [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

namespace NonUnitalAlgebraFiltration

/-- Preceding filtration step $F_{p - 1}$ (equal to $\bot$ at $p = 0$ and `F.step k` at
$p = k + 1$). -/
def prev (F : NonUnitalAlgebraFiltration R B) : ℕ → Submodule R B
  | 0 => ⊥
  | k + 1 => F.step k

@[simp, grind =]
theorem prev_zero (F : NonUnitalAlgebraFiltration R B) : F.prev 0 = ⊥ := rfl

@[simp, grind =]
theorem prev_succ (F : NonUnitalAlgebraFiltration R B) (k : ℕ) : F.prev (k + 1) = F.step k := rfl

theorem prev_le_step (F : NonUnitalAlgebraFiltration R B) (p : ℕ) : F.prev p ≤ F.step p := by
  cases p with
  | zero => simp
  | succ k => exact F.mono (Nat.le_succ k)

/-- Pullback of `F.prev p` into the subtype `↥(F.step p)`. -/
def prevSub (F : NonUnitalAlgebraFiltration R B) (p : ℕ) : Submodule R ↥(F.step p) :=
  (F.prev p).comap (F.step p).subtype

@[simp, grind =]
theorem mem_prevSub_iff (F : NonUnitalAlgebraFiltration R B) {p : ℕ} (x : ↥(F.step p)) :
    x ∈ F.prevSub p ↔ (x : B) ∈ F.prev p := Iff.rfl

theorem mul_mem_prev_left (F : NonUnitalAlgebraFiltration R B) {p q : ℕ} {x y : B}
    (hx : x ∈ F.prev p) (hy : y ∈ F.step q) : x * y ∈ F.prev (p + q) := by
  cases p with
  | zero =>
    rw [prev_zero, Submodule.mem_bot] at hx
    rw [hx, zero_mul]
    exact zero_mem _
  | succ k =>
    rw [Nat.succ_add, prev_succ]
    exact F.mul_mem hx hy

theorem mul_mem_prev_right (F : NonUnitalAlgebraFiltration R B) {p q : ℕ} {x y : B}
    (hx : x ∈ F.step p) (hy : y ∈ F.prev q) : x * y ∈ F.prev (p + q) := by
  cases q with
  | zero =>
    rw [prev_zero, Submodule.mem_bot] at hy
    rw [hy, mul_zero]
    exact zero_mem _
  | succ k =>
    rw [Nat.add_succ, prev_succ]
    exact F.mul_mem hx hy

end NonUnitalAlgebraFiltration

/-- Successive quotient $F_p / F_{p - 1}$ in positive degree $p \ge 1$ of a
`NonUnitalAlgebraFiltration`. -/
abbrev NonUnitalGradedPiece (F : NonUnitalAlgebraFiltration R B) (p : {p : ℕ // 1 ≤ p}) :=
  ↥(F.step p.1) ⧸ F.prevSub p.1

/-- Associated graded nonunital algebra $\mathrm{gr}(B, F) := \bigoplus_{p \ge 1} F_p / F_{p - 1}$
of a nonunital algebra filtration `F`. -/
abbrev AssociatedGradedNonUnital (F : NonUnitalAlgebraFiltration R B) :=
  ⨁ p : {p : ℕ // 1 ≤ p}, NonUnitalGradedPiece F p

/-- Pre-quotient bilinear multiplication `↥(F.step p) →ₗ[R] ↥(F.step q) →ₗ[R]
NonUnitalGradedPiece F (p + q)`. -/
noncomputable def nonUnitalGradedPreMul (F : NonUnitalAlgebraFiltration R B)
    (p q : {n : ℕ // 1 ≤ n}) :
    ↥(F.step p.1) →ₗ[R] ↥(F.step q.1) →ₗ[R]
      NonUnitalGradedPiece F ⟨p.1 + q.1, le_trans p.2 (Nat.le_add_right p.1 q.1)⟩ where
  toFun x :=
    { toFun := fun y ↦ Submodule.mkQ (F.prevSub (p.1 + q.1)) ⟨x.1 * y.1, F.mul_mem x.2 y.2⟩
      map_add' := fun y₁ y₂ ↦ by
        rw [← map_add]
        exact congrArg (Submodule.mkQ _) (Subtype.ext (mul_add x.1 y₁.1 y₂.1))
      map_smul' := fun r y ↦ by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg (Submodule.mkQ _) (Subtype.ext (mul_smul_comm r x.1 y.1)) }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    change Submodule.mkQ (F.prevSub (p.1 + q.1))
        ⟨(x₁.1 + x₂.1) * y.1, F.mul_mem (x₁ + x₂).2 y.2⟩ =
      Submodule.mkQ (F.prevSub (p.1 + q.1)) ⟨x₁.1 * y.1, F.mul_mem x₁.2 y.2⟩ +
        Submodule.mkQ (F.prevSub (p.1 + q.1)) ⟨x₂.1 * y.1, F.mul_mem x₂.2 y.2⟩
    rw [← map_add]
    exact congrArg (Submodule.mkQ _) (Subtype.ext (add_mul x₁.1 x₂.1 y.1))
  map_smul' r x := LinearMap.ext fun y ↦ by
    rw [RingHom.id_apply]
    change Submodule.mkQ (F.prevSub (p.1 + q.1))
        ⟨(r • x.1) * y.1, F.mul_mem (r • x).2 y.2⟩ =
      r • Submodule.mkQ (F.prevSub (p.1 + q.1)) ⟨x.1 * y.1, F.mul_mem x.2 y.2⟩
    rw [← map_smul]
    exact congrArg (Submodule.mkQ _) (Subtype.ext (smul_mul_assoc r x.1 y.1))

/-- Homogeneous multiplication `NonUnitalGradedPiece F p →ₗ[R] NonUnitalGradedPiece F q →ₗ[R]
NonUnitalGradedPiece F (p + q)` induced by multiplication in `B`. -/
noncomputable def nonUnitalGradedPieceMul (F : NonUnitalAlgebraFiltration R B)
    (p q : {n : ℕ // 1 ≤ n}) :
    NonUnitalGradedPiece F p →ₗ[R] NonUnitalGradedPiece F q →ₗ[R]
      NonUnitalGradedPiece F ⟨p.1 + q.1, le_trans p.2 (Nat.le_add_right p.1 q.1)⟩ :=
  LinearMap.liftQ₂ (F.prevSub p.1) (F.prevSub q.1) (nonUnitalGradedPreMul F p q)
    (fun x hx ↦ LinearMap.ext fun y ↦ by
      change Submodule.Quotient.mk
        (⟨x.1 * y.1, F.mul_mem x.2 y.2⟩ : ↥(F.step (p.1 + q.1))) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact F.mul_mem_prev_left hx y.2)
    (fun y hy ↦ LinearMap.ext fun x ↦ by
      change Submodule.Quotient.mk
        (⟨x.1 * y.1, F.mul_mem x.2 y.2⟩ : ↥(F.step (p.1 + q.1))) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact F.mul_mem_prev_right x.2 hy)

@[simp, grind =]
theorem nonUnitalGradedPieceMul_mk (F : NonUnitalAlgebraFiltration R B)
    (p q : {n : ℕ // 1 ≤ n}) (x : ↥(F.step p.1)) (y : ↥(F.step q.1)) :
    nonUnitalGradedPieceMul F p q (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨x.1 * y.1, F.mul_mem x.2 y.2⟩ := rfl

/-- Bilinear multiplication on `AssociatedGradedNonUnital F` assembled from
`nonUnitalGradedPieceMul F` via `DirectSum.toModule`. -/
noncomputable def associatedGradedNonUnitalMul (F : NonUnitalAlgebraFiltration R B) :
    AssociatedGradedNonUnital F →ₗ[R]
      AssociatedGradedNonUnital F →ₗ[R] AssociatedGradedNonUnital F :=
  DirectSum.toModule R _ _ fun p ↦
    { toFun := fun x ↦ DirectSum.toModule R _ _ fun q ↦
        (DirectSum.lof R {n : ℕ // 1 ≤ n} (NonUnitalGradedPiece F)
          ⟨p.1 + q.1, le_trans p.2 (Nat.le_add_right p.1 q.1)⟩).comp
          (nonUnitalGradedPieceMul F p q x)
      map_add' := fun x₁ x₂ ↦ by
        apply DirectSum.linearMap_ext R
        intro q
        ext y
        simp [map_add]
      map_smul' := fun r x ↦ by
        apply DirectSum.linearMap_ext R
        intro q
        ext y
        simp [map_smul] }

noncomputable instance instMulAssociatedGradedNonUnital (F : NonUnitalAlgebraFiltration R B) :
    Mul (AssociatedGradedNonUnital F) where
  mul u v := associatedGradedNonUnitalMul F u v

@[simp, grind =]
theorem associatedGradedNonUnital_lof_mul_lof (F : NonUnitalAlgebraFiltration R B)
    (p q : {n : ℕ // 1 ≤ n}) (x : NonUnitalGradedPiece F p) (y : NonUnitalGradedPiece F q) :
    DirectSum.lof R {n : ℕ // 1 ≤ n} (NonUnitalGradedPiece F) p x *
      DirectSum.lof R {n : ℕ // 1 ≤ n} (NonUnitalGradedPiece F) q y =
      DirectSum.lof R {n : ℕ // 1 ≤ n} (NonUnitalGradedPiece F)
        ⟨p.1 + q.1, le_trans p.2 (Nat.le_add_right p.1 q.1)⟩
        (nonUnitalGradedPieceMul F p q x y) := by
  change associatedGradedNonUnitalMul F (DirectSum.lof R _ _ p x) (DirectSum.lof R _ _ q y) = _
  simp [associatedGradedNonUnitalMul]

private theorem lof_mk_cast_deg (F : NonUnitalAlgebraFiltration R B)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m = n)
    (a : B) (ham : a ∈ F.step m) (han : a ∈ F.step n) :
    DirectSum.lof R {k : ℕ // 1 ≤ k} (NonUnitalGradedPiece F) ⟨m, hm⟩
        (Submodule.Quotient.mk ⟨a, ham⟩) =
      DirectSum.lof R {k : ℕ // 1 ≤ k} (NonUnitalGradedPiece F) ⟨n, hn⟩
        (Submodule.Quotient.mk ⟨a, han⟩) := by
  subst hmn
  rfl

noncomputable instance instNonUnitalNonAssocRingAssociatedGradedNonUnital
    (F : NonUnitalAlgebraFiltration R B) :
    NonUnitalNonAssocRing (AssociatedGradedNonUnital F) where
  __ := (inferInstance : AddCommGroup (AssociatedGradedNonUnital F))
  __ := instMulAssociatedGradedNonUnital F
  left_distrib u v w := (associatedGradedNonUnitalMul F u).map_add v w
  right_distrib u v w := by
    change associatedGradedNonUnitalMul F (u + v) w =
      associatedGradedNonUnitalMul F u w + associatedGradedNonUnitalMul F v w
    rw [map_add, LinearMap.add_apply]
  zero_mul u := by
    change associatedGradedNonUnitalMul F 0 u = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_zero u := (associatedGradedNonUnitalMul F u).map_zero

noncomputable instance instNonUnitalRingAssociatedGradedNonUnital
    (F : NonUnitalAlgebraFiltration R B) :
    NonUnitalRing (AssociatedGradedNonUnital F) where
  __ := instNonUnitalNonAssocRingAssociatedGradedNonUnital F
  mul_assoc u v w := by
    have hassoc :
        ∀ (p q r : {n : ℕ // 1 ≤ n}) (x : NonUnitalGradedPiece F p)
          (y : NonUnitalGradedPiece F q) (z : NonUnitalGradedPiece F r),
          (DirectSum.lof R _ _ p x * DirectSum.lof R _ _ q y) * DirectSum.lof R _ _ r z =
            DirectSum.lof R _ _ p x * (DirectSum.lof R _ _ q y * DirectSum.lof R _ _ r z) := by
      intro p q r x y z
      induction x using Submodule.Quotient.induction_on with | _ a =>
      induction y using Submodule.Quotient.induction_on with | _ b =>
      induction z using Submodule.Quotient.induction_on with | _ c =>
      simp only [associatedGradedNonUnital_lof_mul_lof]
      rw [nonUnitalGradedPieceMul_mk, nonUnitalGradedPieceMul_mk,
        nonUnitalGradedPieceMul_mk, nonUnitalGradedPieceMul_mk]
      have hmul : a.1 * b.1 * c.1 = a.1 * (b.1 * c.1) := mul_assoc a.1 b.1 c.1
      have hc : (⟨a.1 * (b.1 * c.1), F.mul_mem a.2 (F.mul_mem b.2 c.2)⟩ :
          ↥(F.step (p.1 + (q.1 + r.1)))) =
          ⟨a.1 * b.1 * c.1, hmul ▸ F.mul_mem a.2 (F.mul_mem b.2 c.2)⟩ :=
        Subtype.ext hmul.symm
      rw [hc]
      exact lof_mk_cast_deg F _ _ (Nat.add_assoc p.1 q.1 r.1) (a.1 * b.1 * c.1) _ _
    induction u using DirectSum.induction_on with
    | zero => simp only [zero_mul]
    | add u₁ u₂ hu₁ hu₂ => simp only [add_mul, hu₁, hu₂]
    | of p x =>
      induction v using DirectSum.induction_on with
      | zero => simp only [mul_zero, zero_mul]
      | add v₁ v₂ hv₁ hv₂ => simp only [mul_add, add_mul, hv₁, hv₂]
      | of q y =>
        induction w using DirectSum.induction_on with
        | zero => simp only [mul_zero]
        | add w₁ w₂ hw₁ hw₂ => simp only [mul_add, hw₁, hw₂]
        | of r z => exact hassoc p q r x y z

noncomputable instance instIsScalarTowerAssociatedGradedNonUnital
    (F : NonUnitalAlgebraFiltration R B) :
    IsScalarTower R (AssociatedGradedNonUnital F) (AssociatedGradedNonUnital F) where
  smul_assoc r u v := by
    change associatedGradedNonUnitalMul F (r • u) v = r • associatedGradedNonUnitalMul F u v
    rw [map_smul, LinearMap.smul_apply]

noncomputable instance instSMulCommClassAssociatedGradedNonUnital
    (F : NonUnitalAlgebraFiltration R B) :
    SMulCommClass R (AssociatedGradedNonUnital F) (AssociatedGradedNonUnital F) where
  smul_comm r u v := by
    change r • associatedGradedNonUnitalMul F u v = associatedGradedNonUnitalMul F u (r • v)
    rw [(associatedGradedNonUnitalMul F u).map_smul]

end AssociatedGradedNonUnital

section AssociatedGradedCongr

variable {R : Type*} {B₁ B₂ : Type*} [CommRing R]
  [NonUnitalRing B₁] [Module R B₁] [IsScalarTower R B₁ B₁] [SMulCommClass R B₁ B₁]
  [NonUnitalRing B₂] [Module R B₂] [IsScalarTower R B₂ B₂] [SMulCommClass R B₂ B₂]

/-- Filtered nonunital algebra homomorphism on associated graded algebras induced by a
filtration-preserving `f : B₁ →ₙₐ[R] B₂`. -/
noncomputable def associatedGradedNonUnitalMap
    {F₁ : NonUnitalAlgebraFiltration R B₁} {F₂ : NonUnitalAlgebraFiltration R B₂}
    (f : B₁ →ₙₐ[R] B₂) (hf : ∀ p : ℕ, (F₁.step p).map (LinearMap.ofClass f) ≤ F₂.step p) :
    AssociatedGradedNonUnital F₁ →ₙₐ[R] AssociatedGradedNonUnital F₂ :=
  let pieceMap (p : {n : ℕ // 1 ≤ n}) :
      NonUnitalGradedPiece F₁ p →ₗ[R] NonUnitalGradedPiece F₂ p :=
    Submodule.mapQ (F₁.prevSub p.1) (F₂.prevSub p.1)
      { toFun := fun x ↦ ⟨f x.1, hf p.1 ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul f r x.1) }
      (by
        rintro ⟨x, hx⟩ hprev
        change f x ∈ F₂.prev p.1
        rcases p with ⟨_ | k, hk⟩
        · omega
        · exact hf k ⟨x, hprev, rfl⟩)
  let linMap : AssociatedGradedNonUnital F₁ →ₗ[R] AssociatedGradedNonUnital F₂ :=
    DirectSum.toModule R _ _ fun p ↦
      (DirectSum.lof R {n : ℕ // 1 ≤ n} (NonUnitalGradedPiece F₂) p).comp (pieceMap p)
  { toFun := linMap
    map_smul' := map_smul linMap
    map_zero' := map_zero linMap
    map_add' := map_add linMap
    map_mul' := fun u v ↦ by
      have hmul : ∀ (p q : {n : ℕ // 1 ≤ n}) (x : NonUnitalGradedPiece F₁ p)
          (y : NonUnitalGradedPiece F₁ q),
          linMap (DirectSum.lof R _ _ p x * DirectSum.lof R _ _ q y) =
            linMap (DirectSum.lof R _ _ p x) * linMap (DirectSum.lof R _ _ q y) := by
        intro p q x y
        induction x using Submodule.Quotient.induction_on with | _ a =>
        induction y using Submodule.Quotient.induction_on with | _ b =>
        simp only [associatedGradedNonUnital_lof_mul_lof, nonUnitalGradedPieceMul_mk,
          linMap, DirectSum.toModule_lof, LinearMap.comp_apply, pieceMap, Submodule.mapQ_apply]
        congr 2
        exact Subtype.ext (map_mul f a.1 b.1)
      induction u using DirectSum.induction_on with
      | zero => simp
      | add u₁ u₂ hu₁ hu₂ => simp only [add_mul, map_add, hu₁, hu₂]
      | of p x =>
        induction v using DirectSum.induction_on with
        | zero => simp
        | add v₁ v₂ hv₁ hv₂ => simp only [mul_add, map_add, hv₁, hv₂]
        | of q y => exact hmul p q x y }

@[simp, grind =]
theorem associatedGradedNonUnitalMap_lof_mk
    {F₁ : NonUnitalAlgebraFiltration R B₁} {F₂ : NonUnitalAlgebraFiltration R B₂}
    (f : B₁ →ₙₐ[R] B₂) (hf : ∀ p : ℕ, (F₁.step p).map (LinearMap.ofClass f) ≤ F₂.step p)
    (p : {n : ℕ // 1 ≤ n}) (x : ↥(F₁.step p.1)) :
    associatedGradedNonUnitalMap f hf
        (DirectSum.lof R _ (NonUnitalGradedPiece F₁) p (Submodule.Quotient.mk x)) =
      DirectSum.lof R _ (NonUnitalGradedPiece F₂) p
        (Submodule.Quotient.mk ⟨f x.1, hf p.1 ⟨x.1, x.2, rfl⟩⟩) := by
  simp [associatedGradedNonUnitalMap]

/-- **Invariance of associated graded nonunital algebras under filtered algebra equivalence**:
a nonunital algebra equivalence `e : B₁ ≃ₙₐ[R] B₂` carrying `F₁.step p` onto `F₂.step p` for all
`p : ℕ` induces a canonical nonunital algebra equivalence
`AssociatedGradedNonUnital F₁ ≃ₙₐ[R] AssociatedGradedNonUnital F₂`. -/
noncomputable def associatedGradedNonUnitalCongr
    {F₁ : NonUnitalAlgebraFiltration R B₁} {F₂ : NonUnitalAlgebraFiltration R B₂}
    (e : B₁ ≃ₙₐ[R] B₂)
    (he : ∀ p : ℕ, (F₁.step p).map (nonUnitalAlgEquivToLinearEquiv e).toLinearMap = F₂.step p) :
    AssociatedGradedNonUnital F₁ ≃ₙₐ[R] AssociatedGradedNonUnital F₂ :=
  have hf : ∀ p : ℕ,
      (F₁.step p).map (LinearMap.ofClass e.toNonUnitalAlgHom) ≤ F₂.step p := fun p ↦ by
    rw [← he p]
    rfl
  have hg : ∀ p : ℕ,
      (F₂.step p).map (LinearMap.ofClass e.symm.toNonUnitalAlgHom) ≤ F₁.step p := by
    intro p
    rintro _ ⟨y, hy, rfl⟩
    rw [← he p] at hy
    rcases hy with ⟨x, hx, rfl⟩
    change e.symm (e x) ∈ F₁.step p
    rwa [e.symm_apply_apply]
  nonUnitalAlgEquivOfHom
    (associatedGradedNonUnitalMap e.toNonUnitalAlgHom hf)
    (associatedGradedNonUnitalMap e.symm.toNonUnitalAlgHom hg)
    (NonUnitalAlgHom.ext fun z ↦ by
      induction z using DirectSum.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | of p q =>
        induction q using Submodule.Quotient.induction_on with | _ y =>
        change associatedGradedNonUnitalMap e.toNonUnitalAlgHom hf
          (associatedGradedNonUnitalMap e.symm.toNonUnitalAlgHom hg
            (DirectSum.lof R _ _ p (Submodule.Quotient.mk y))) =
          DirectSum.lof R _ _ p (Submodule.Quotient.mk y)
        rw [associatedGradedNonUnitalMap_lof_mk, associatedGradedNonUnitalMap_lof_mk]
        congr 2
        exact Subtype.ext (e.apply_symm_apply y.1))
    (NonUnitalAlgHom.ext fun z ↦ by
      induction z using DirectSum.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | of p q =>
        induction q using Submodule.Quotient.induction_on with | _ x =>
        change associatedGradedNonUnitalMap e.symm.toNonUnitalAlgHom hg
          (associatedGradedNonUnitalMap e.toNonUnitalAlgHom hf
            (DirectSum.lof R _ _ p (Submodule.Quotient.mk x))) =
          DirectSum.lof R _ _ p (Submodule.Quotient.mk x)
        rw [associatedGradedNonUnitalMap_lof_mk, associatedGradedNonUnitalMap_lof_mk]
        congr 2
        exact Subtype.ext (e.symm_apply_apply x.1))

@[simp, grind =]
theorem associatedGradedNonUnitalCongr_lof_mk
    {F₁ : NonUnitalAlgebraFiltration R B₁} {F₂ : NonUnitalAlgebraFiltration R B₂}
    (e : B₁ ≃ₙₐ[R] B₂)
    (he : ∀ p : ℕ, (F₁.step p).map (nonUnitalAlgEquivToLinearEquiv e).toLinearMap = F₂.step p)
    (p : {n : ℕ // 1 ≤ n}) (x : ↥(F₁.step p.1)) :
    associatedGradedNonUnitalCongr e he
        (DirectSum.lof R _ (NonUnitalGradedPiece F₁) p (Submodule.Quotient.mk x)) =
      DirectSum.lof R _ (NonUnitalGradedPiece F₂) p
        (Submodule.Quotient.mk ⟨e x.1, by rw [← he p.1]; exact ⟨x.1, x.2, rfl⟩⟩) := by
  simp [associatedGradedNonUnitalCongr]

end AssociatedGradedCongr

/-! ### 6. The PBW Filtration on $\mathcal{U}^+(L)$ -/

section FiltrationPos

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Generating word set for the `p`-th PBW filtration step of $\mathcal{U}^+(L)$: nonempty words
`nonEmptyProd (l.map (ιPosLinear R L)) _` of length `1 ≤ l.length ≤ p` (empty at `p = 0`). -/
def filtrationPosWords (p : ℕ) : Set (NonUnitalUniversalEnveloping R L) :=
  {u | ∃ (l : List L) (hne : l ≠ []),
    l.length ≤ p ∧ nonEmptyProd (l.map (ιPosLinear R L)) (by simpa using hne) = u}

/-- The `p`-th PBW filtration submodule $F_p(\mathcal{U}^+(L)) \subseteq \mathcal{U}^+(L)$, equal
to $\bot$ at $p = 0$ and spanned by nonempty products $\iota_0(x_1)\cdots\iota_0(x_q)$ of length
$1 \le q \le p$ for $p \ge 1$. -/
noncomputable def filtrationPosSubmodule (p : ℕ) :
    Submodule R (NonUnitalUniversalEnveloping R L) :=
  Submodule.span R (filtrationPosWords R L p)

@[simp, grind =]
theorem filtrationPosSubmodule_zero : filtrationPosSubmodule R L 0 = ⊥ := by
  rw [filtrationPosSubmodule, Submodule.span_eq_bot]
  rintro _ ⟨l, hne, hlen, rfl⟩
  exact absurd (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)) hne

theorem filtrationPosSubmodule_mono : Monotone (filtrationPosSubmodule R L) := by
  intro p q hpq
  apply Submodule.span_mono
  rintro _ ⟨l, hne, hlen, rfl⟩
  exact ⟨l, hne, hlen.trans hpq, rfl⟩

theorem ιPosLinear_mem_filtrationPosSubmodule_one (x : L) :
    ιPosLinear R L x ∈ filtrationPosSubmodule R L 1 :=
  Submodule.subset_span ⟨[x], List.cons_ne_nil x [], le_rfl, rfl⟩

theorem nonEmptyProd_ιPosLinear_mem_filtrationPosSubmodule {p : ℕ} (l : List L) (hne : l ≠ [])
    (hlen : l.length ≤ p) :
    nonEmptyProd (l.map (ιPosLinear R L)) (by simpa using hne) ∈ filtrationPosSubmodule R L p :=
  Submodule.subset_span ⟨l, hne, hlen, rfl⟩

theorem filtrationPosSubmodule_mul_mem {p q : ℕ} {u v : NonUnitalUniversalEnveloping R L}
    (hu : u ∈ filtrationPosSubmodule R L p) (hv : v ∈ filtrationPosSubmodule R L q) :
    u * v ∈ filtrationPosSubmodule R L (p + q) := by
  refine Submodule.span_induction ?_ (by rw [zero_mul]; exact zero_mem _)
    (fun a₁ a₂ _ _ ha₁ ha₂ ↦ by rw [add_mul]; exact add_mem ha₁ ha₂)
    (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hu
  rintro _ ⟨l₁, hne₁, hlen₁, rfl⟩
  refine Submodule.span_induction ?_ (by rw [mul_zero]; exact zero_mem _)
    (fun b₁ b₂ _ _ hb₁ hb₂ ↦ by rw [mul_add]; exact add_mem hb₁ hb₂)
    (fun r b _ hb ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hb) hv
  rintro _ ⟨l₂, hne₂, hlen₂, rfl⟩
  have happ_ne : l₁ ++ l₂ ≠ [] := by simp [hne₁]
  have hprod :
      nonEmptyProd (l₁.map (ιPosLinear R L)) (by simpa using hne₁) *
        nonEmptyProd (l₂.map (ιPosLinear R L)) (by simpa using hne₂) =
      nonEmptyProd ((l₁ ++ l₂).map (ιPosLinear R L)) (by simpa using happ_ne) := by
    have hcongr : ∀ {xs ys : List (NonUnitalUniversalEnveloping R L)} (hxy : xs = ys)
        (hx : xs ≠ []) (hy : ys ≠ []),
        nonEmptyProd xs hx = nonEmptyProd ys hy := by
      rintro xs _ rfl _ _
      rfl
    rw [← nonEmptyProd_append]
    exact hcongr List.map_append.symm _ _
  rw [hprod]
  exact Submodule.subset_span
    ⟨l₁ ++ l₂, happ_ne, by simpa [List.length_append] using Nat.add_le_add hlen₁ hlen₂, rfl⟩

theorem iSup_filtrationPosSubmodule_eq_top :
    ⨆ p : ℕ, filtrationPosSubmodule R L p = ⊤ := by
  rw [eq_top_iff]
  rintro u -
  induction u using induction_ιPos R L with
  | ι x =>
    exact Submodule.mem_iSup_of_mem 1 (ιPosLinear_mem_filtrationPosSubmodule_one R L x)
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | smul r a ha => exact Submodule.smul_mem _ r ha
  | mul a b ha hb =>
    rcases (Submodule.mem_iSup_of_directed _ (filtrationPosSubmodule_mono R L).directed_le).mp ha
      with ⟨p, hp⟩
    rcases (Submodule.mem_iSup_of_directed _ (filtrationPosSubmodule_mono R L).directed_le).mp hb
      with ⟨q, hq⟩
    exact Submodule.mem_iSup_of_mem (p + q) (filtrationPosSubmodule_mul_mem R L hp hq)

/-- **The PBW filtration on $\mathcal{U}^+(L)$** packaged as a
`NonUnitalAlgebraFiltration R (NonUnitalUniversalEnveloping R L)`. -/
noncomputable def filtrationPos :
    NonUnitalAlgebraFiltration R (NonUnitalUniversalEnveloping R L) where
  step := filtrationPosSubmodule R L
  step_zero := filtrationPosSubmodule_zero R L
  mono := filtrationPosSubmodule_mono R L
  exhaustive := iSup_filtrationPosSubmodule_eq_top R L
  mul_mem := filtrationPosSubmodule_mul_mem R L

@[simp, grind =]
theorem filtrationPos_step (p : ℕ) :
    (filtrationPos R L).step p = filtrationPosSubmodule R L p := rfl

/-- Exact comparison between `filtrationPos R L` and the unital PBW filtration on
$\mathcal{U}(L)$: an element `u : U⁺(L)` lies in `filtrationPosSubmodule R L p` iff its image in
`U(L)` lies in `pbwFiltration R L p`. -/
theorem toUnitalEnvelopingAlgHom_mem_pbwFiltration_iff
    {p : ℕ} (u : NonUnitalUniversalEnveloping R L) :
    toUnitalEnvelopingAlgHom R L u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L p ↔
      u ∈ filtrationPosSubmodule R L p := by
  constructor
  · intro hu
    let π : UniversalEnvelopingAlgebra R L →ₗ[R] NonUnitalUniversalEnveloping R L :=
      { toFun := fun w ↦ (unitalToUnitizationPos R L w).snd
        map_add' := fun w₁ w₂ ↦ by rw [map_add, Unitization.snd_add]
        map_smul' := fun r w ↦ by rw [RingHom.id_apply, map_smul, Unitization.snd_smul] }
    have hπ_img : ∀ v : NonUnitalUniversalEnveloping R L,
        π (toUnitalEnvelopingAlgHom R L v) = v := by
      intro v
      change fromAugmentationAlgHom R L (toAugmentationAlgHom R L v) = v
      exact (nonUnitalEnvelopingEquivAugmentation R L).symm_apply_apply v
    have hle :
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L p ≤
          (filtrationPosSubmodule R L p).comap π := by
      rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_le_iff]
      intro l hl
      rw [Submodule.mem_comap]
      cases l with
      | nil =>
        change (unitalToUnitizationPos R L 1).snd ∈ _
        rw [map_one, Unitization.snd_one]
        exact zero_mem _
      | cons x xs =>
        have hne : x :: xs ≠ [] := List.cons_ne_nil x xs
        set w := nonEmptyProd ((x :: xs).map (ιPosLinear R L)) (by simp)
        have hw_img : toUnitalEnvelopingAlgHom R L w =
            ((x :: xs).map ⇑(UniversalEnvelopingAlgebra.ι R)).prod := by
          have hmap := map_nonEmptyProd (toUnitalEnvelopingAlgHom R L)
            ((x :: xs).map (ιPosLinear R L)) (by simp)
          rw [hmap, nonEmptyProd_eq_prod]
          congr 1
          simp only [List.map_map, Function.comp_def, toUnitalEnvelopingAlgHom_ιPosLinear]
        rw [← hw_img, hπ_img w]
        exact nonEmptyProd_ιPosLinear_mem_filtrationPosSubmodule R L (x :: xs) hne hl
    rw [← hπ_img u]
    exact hle hu
  · intro hu
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hu
    rintro _ ⟨l, hne, hlen, rfl⟩
    have hmap := map_nonEmptyProd (toUnitalEnvelopingAlgHom R L)
      (l.map (ιPosLinear R L)) (by simpa using hne)
    rw [hmap, nonEmptyProd_eq_prod]
    have hlist : (l.map (ιPosLinear R L)).map ⇑(toUnitalEnvelopingAlgHom R L) =
        l.map ⇑(UniversalEnvelopingAlgebra.ι R) := by
      simp only [List.map_map, Function.comp_def, toUnitalEnvelopingAlgHom_ιPosLinear]
    rw [hlist]
    exact TauCeti.UniversalEnvelopingAlgebra.prod_map_ι_mem_pbwFiltration R L hlen

/-- Every element of `pbwFiltration R L p` decomposes into its scalar augmentation plus the image
of an element of `filtrationPosSubmodule R L p`. -/
theorem exists_filtrationPos_add_algebraMap_of_mem_pbwFiltration
    {p : ℕ} {w : UniversalEnvelopingAlgebra R L}
    (hw : w ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L p) :
    ∃ u ∈ filtrationPosSubmodule R L p,
      w = algebraMap R (UniversalEnvelopingAlgebra R L) (Coalgebra.counit (R := R) w) +
        toUnitalEnvelopingAlgHom R L u := by
  let w₀ := w - algebraMap R (UniversalEnvelopingAlgebra R L) (Coalgebra.counit (R := R) w)
  have hw₀_aug : w₀ ∈ AugmentationSubalgebra R L := by
    rw [mem_augmentationSubalgebra_iff]
    simp [w₀]
  let u := (nonUnitalEnvelopingEquivAugmentation R L).symm ⟨w₀, hw₀_aug⟩
  have hu_img : toUnitalEnvelopingAlgHom R L u = w₀ := by
    change (nonUnitalEnvelopingEquivAugmentation R L u : UniversalEnvelopingAlgebra R L) = w₀
    rw [(nonUnitalEnvelopingEquivAugmentation R L).apply_symm_apply]
  have hw₀_filt : w₀ ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L p :=
    sub_mem hw (TauCeti.UniversalEnvelopingAlgebra.algebraMap_mem_pbwFiltration R L _ p)
  have hu_filt : u ∈ filtrationPosSubmodule R L p :=
    (toUnitalEnvelopingAlgHom_mem_pbwFiltration_iff R L u).mp (hu_img.symm ▸ hw₀_filt)
  exact ⟨u, hu_filt, by rw [hu_img]; simp [w₀]⟩

/-- Inclusion of `filtrationPos R L` into `wordFiltration (UniversalEnvelopingAlgebra.ι R)`. -/
noncomputable def filtrationPosStepToWordFiltration (p : ℕ) :
    ↥((filtrationPos R L).step p) →ₗ[R]
      ↥(TauCeti.Algebra.wordFiltration
        (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).toLinearMap
        p) where
  toFun x := ⟨toUnitalEnvelopingAlgHom R L x.1, by
    rw [← TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_def]
    exact (toUnitalEnvelopingAlgHom_mem_pbwFiltration_iff R L x.1).mpr x.2⟩
  map_add' x y := Subtype.ext (map_add (toUnitalEnvelopingAlgHom R L) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (toUnitalEnvelopingAlgHom R L) r x.1)

/-- For every positive degree $p \ge 1$, the inclusion $\mathcal{U}^+(L) \hookrightarrow
\mathcal{U}(L)$ induces a canonical `R`-linear isomorphism between the $p$-th graded piece of
$\mathrm{gr}(\mathcal{U}^+(L))$ and `PBWGradedPiece R L p`. -/
noncomputable def gradedPiecePosEquivUnital (p : {n : ℕ // 1 ≤ n}) :
    NonUnitalGradedPiece (filtrationPos R L) p ≃ₗ[R]
      TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece R L p.1 :=
  let fStep := filtrationPosStepToWordFiltration R L p.1
  have hprev :
      ∀ x : ↥((filtrationPos R L).step p.1),
        x ∈ (filtrationPos R L).prevSub p.1 ↔
          fStep x ∈ TauCeti.Algebra.wordFiltration.previousRestricted
            (UniversalEnvelopingAlgebra.ι R :
              L →ₗ⁅R⁆ UniversalEnvelopingAlgebra R L).toLinearMap p.1 := by
    intro x
    rcases p with ⟨_ | k, hp⟩
    · omega
    · rw [NonUnitalAlgebraFiltration.mem_prevSub_iff, NonUnitalAlgebraFiltration.prev_succ,
        TauCeti.Algebra.wordFiltration.mem_previousRestricted_iff,
        ← TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_def,
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ]
      exact (toUnitalEnvelopingAlgHom_mem_pbwFiltration_iff R L x.1).symm
  let qHom : NonUnitalGradedPiece (filtrationPos R L) p →ₗ[R]
      TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece R L p.1 :=
    Submodule.mapQ ((filtrationPos R L).prevSub p.1) _ fStep fun x hx ↦ (hprev x).mp hx
  LinearEquiv.ofBijective qHom
    ⟨fun a b hab ↦ by
      induction a using Submodule.Quotient.induction_on with | _ x =>
      induction b using Submodule.Quotient.induction_on with | _ y =>
      rw [← sub_eq_zero, ← map_sub] at hab
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub]
      change Submodule.Quotient.mk (fStep (x - y)) = 0 at hab
      rw [Submodule.Quotient.mk_eq_zero] at hab ⊢
      exact (hprev (x - y)).mpr hab,
     fun q ↦ by
      induction q using Submodule.Quotient.induction_on with | _ w =>
      have hw_pbw : w.1 ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L p.1 := by
        rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_def]
        exact w.2
      obtain ⟨u, hu, hwu⟩ :=
        exists_filtrationPos_add_algebraMap_of_mem_pbwFiltration R L hw_pbw
      refine ⟨Submodule.Quotient.mk ⟨u, hu⟩, ?_⟩
      change Submodule.Quotient.mk (fStep ⟨u, hu⟩) = Submodule.Quotient.mk w
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub,
        TauCeti.Algebra.wordFiltration.gradedPiece_mk_eq_zero_iff,
        ← TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_def]
      rcases p with ⟨_ | k, hp⟩
      · omega
      · change toUnitalEnvelopingAlgHom R L u - w.1 ∈
          TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious R L (k + 1)
        rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ]
        have hdiff : toUnitalEnvelopingAlgHom R L u - w.1 =
            -algebraMap R (UniversalEnvelopingAlgebra R L) (Coalgebra.counit (R := R) w.1) := by
          apply eq_neg_of_add_eq_zero_left
          set c := algebraMap R (UniversalEnvelopingAlgebra R L) (Coalgebra.counit (R := R) w.1)
          have hwu' : w.1 = c + toUnitalEnvelopingAlgHom R L u := hwu
          rw [hwu']
          abel
        rw [hdiff]
        exact neg_mem
          (TauCeti.UniversalEnvelopingAlgebra.algebraMap_mem_pbwFiltration R L _ k)⟩

@[simp, grind =]
theorem gradedPiecePosEquivUnital_mk (p : {n : ℕ // 1 ≤ n})
    (x : ↥((filtrationPos R L).step p.1)) :
    gradedPiecePosEquivUnital R L p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (filtrationPosStepToWordFiltration R L p.1 x) := rfl

end FiltrationPos

/-! ### 7. The Positive Symmetric Algebra $S^+(L) = \bigoplus_{p \ge 1} S^p(L)$ -/

section SymmetricAlgebraPos

variable (R : Type u) (M : Type v) [CommRing R] [AddCommMonoid M] [Module R M]

/-- The positive symmetric algebra $S^+(M) := \ker(\mathrm{algebraMapInv}) \subseteq S(M)$,
realized as a `NonUnitalSubalgebra R (SymmetricAlgebra R M)`. -/
noncomputable def SymmetricAlgebraPos : NonUnitalSubalgebra R (SymmetricAlgebra R M) :=
  ((HomogeneousIdeal.irrelevant
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).toIdeal.restrictScalars R)
    |>.toNonUnitalSubalgebra fun x y hx hy ↦ by
      rw [Submodule.restrictScalars_mem] at hx hy ⊢
      exact Ideal.mul_mem_right y _ hx

@[simp, grind =]
theorem mem_symmetricAlgebraPos_iff {s : SymmetricAlgebra R M} :
    s ∈ SymmetricAlgebraPos R M ↔ SymmetricAlgebra.algebraMapInv s = 0 := by
  change s ∈ (HomogeneousIdeal.irrelevant
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).toIdeal ↔ _
  rw [HomogeneousIdeal.mem_iff,
    TauCeti.SymmetricAlgebra.mem_irrelevant_iff_algebraMapInv_eq_zero]

theorem homogeneousSubmodule_le_symmetricAlgebraPos {p : ℕ} (hp : 1 ≤ p) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p ≤
      (SymmetricAlgebraPos R M).toSubmodule := by
  intro s hs
  change s ∈ SymmetricAlgebraPos R M
  rw [mem_symmetricAlgebraPos_iff,
    ← TauCeti.SymmetricAlgebra.mem_irrelevant_iff_algebraMapInv_eq_zero,
    HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply]
  simp [DirectSum.decompose_of_mem_ne _ hs (Nat.ne_of_gt hp)]

/-- Inclusion of the $p$-th symmetric power $S^p(M)$ ($p \ge 1$) into $S^+(M)$. -/
noncomputable def symPosSummandInclusion (p : {n : ℕ // 1 ≤ n}) :
    ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p.1) →ₗ[R] SymmetricAlgebraPos R M :=
  Submodule.inclusion (homogeneousSubmodule_le_symmetricAlgebraPos R M p.2)

/-- Canonical inclusion of the positive-degree direct sum into the full graded direct sum. -/
noncomputable def symPosToAmbient :
    (⨁ p : {n : ℕ // 1 ≤ n},
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p.1)) →ₗ[R]
      ⨁ i : ℕ, ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M i) :=
  DirectSum.toModule R _ _ fun p ↦
    DirectSum.lof R ℕ (fun i ↦ ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M i)) p.1

/-- Canonical projection from the full graded direct sum onto positive degrees $p \ge 1$. -/
noncomputable def symAmbientToPos :
    (⨁ i : ℕ, ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M i)) →ₗ[R]
      ⨁ p : {n : ℕ // 1 ≤ n},
        ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p.1) :=
  DirectSum.toModule R _ _ fun i ↦
    if hi : 1 ≤ i then
      DirectSum.lof R {n : ℕ // 1 ≤ n}
        (fun m ↦ ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M m.1)) ⟨i, hi⟩
    else 0

theorem symAmbientToPos_comp_symPosToAmbient :
    (symAmbientToPos R M).comp (symPosToAmbient R M) = LinearMap.id := by
  apply DirectSum.linearMap_ext R
  intro ⟨p, hp⟩
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, symPosToAmbient, symAmbientToPos,
    DirectSum.toModule_lof]
  split_ifs
  rfl

theorem symPos_subtype_comp_toModule :
    (SymmetricAlgebraPos R M).toSubmodule.subtype.comp
        (DirectSum.toModule R {n : ℕ // 1 ≤ n} (SymmetricAlgebraPos R M)
          (symPosSummandInclusion R M)) =
      (DirectSum.coeLinearMap (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).comp
        (symPosToAmbient R M) := by
  apply DirectSum.linearMap_ext R
  intro ⟨p, hp⟩
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
    LinearMap.comp_apply, LinearMap.comp_apply, symPosToAmbient, DirectSum.toModule_lof,
    DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  rfl

theorem symPosToAmbient_symAmbientToPos
    (d : ⨁ i : ℕ, ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M i)) :
    symPosToAmbient R M (symAmbientToPos R M d) =
      d - DirectSum.of
        (fun i ↦ ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M i)) 0 (d 0) := by
  let ℳ := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  have kill0 : ∀ y : ↥(ℳ 0),
      symAmbientToPos R M (DirectSum.of (fun i ↦ ↥(ℳ i)) 0 y) = 0 := by
    intro y
    change symAmbientToPos R M (DirectSum.lof R ℕ (fun i ↦ ↥(ℳ i)) 0 y) = 0
    rw [symAmbientToPos, DirectSum.toModule_lof]
    split_ifs with h0
    · omega
    · rfl
  induction d using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    cases i with
    | zero => rw [kill0, map_zero, DirectSum.of_eq_same, sub_self]
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      change symPosToAmbient R M
        (symAmbientToPos R M (DirectSum.lof R ℕ (fun i ↦ ↥(ℳ i)) (k + 1) y)) = _
      rw [symAmbientToPos, DirectSum.toModule_lof]
      have hdite :
          (if hi : 1 ≤ k + 1 then
            DirectSum.lof R {n : ℕ // 1 ≤ n} (fun m ↦ ↥(ℳ m.1)) ⟨k + 1, hi⟩ y
          else (0 : ↥(ℳ (k + 1)) →ₗ[R] _) y) =
            DirectSum.lof R {n : ℕ // 1 ≤ n} (fun m ↦ ↥(ℳ m.1)) ⟨k + 1, hk⟩ y := by
        split_ifs
        rfl
      change symPosToAmbient R M
        (if hi : 1 ≤ k + 1 then
          DirectSum.lof R {n : ℕ // 1 ≤ n} (fun m ↦ ↥(ℳ m.1)) ⟨k + 1, hi⟩ y
        else (0 : ↥(ℳ (k + 1)) →ₗ[R] _) y) = _
      rw [hdite, symPosToAmbient, DirectSum.toModule_lof, DirectSum.lof_eq_of]
      have h0 : (DirectSum.of (fun i ↦ ↥(ℳ i)) (k + 1) y) 0 = 0 :=
        DirectSum.of_eq_of_ne (k + 1) 0 y (Nat.succ_ne_zero k).symm
      rw [h0, map_zero, sub_zero]
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv, DirectSum.add_apply, map_add, add_sub_add_comm]

/-- Graded direct-sum `R`-linear equivalence identifying the positive symmetric algebra
$S^+(M)$ with $\bigoplus_{p \ge 1} S^p(M)$. -/
noncomputable def symmetricAlgebraPosGradedEquiv :
    (⨁ p : {n : ℕ // 1 ≤ n},
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p.1)) ≃ₗ[R]
      SymmetricAlgebraPos R M :=
  let ℳ := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  LinearEquiv.ofLinearMap
    (DirectSum.toModule R {n : ℕ // 1 ≤ n} (SymmetricAlgebraPos R M)
      (symPosSummandInclusion R M))
    ((symAmbientToPos R M).comp
      ((DirectSum.decomposeLinearEquiv ℳ).toLinearMap.comp
        (SymmetricAlgebraPos R M).toSubmodule.subtype))
    (LinearMap.ext fun ⟨s, hs⟩ ↦ by
      have h0' : DirectSum.decompose ℳ s 0 = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero, ← GradedRing.proj_apply,
          ← HomogeneousIdeal.mem_irrelevant_iff,
          TauCeti.SymmetricAlgebra.mem_irrelevant_iff_algebraMapInv_eq_zero]
        exact (mem_symmetricAlgebraPos_iff R M).mp hs
      apply Subtype.ext
      have hsub := LinearMap.congr_fun (symPos_subtype_comp_toModule R M)
        (symAmbientToPos R M (DirectSum.decompose ℳ s))
      rw [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.comp_apply,
        symPosToAmbient_symAmbientToPos R M, h0', map_zero, sub_zero] at hsub
      exact hsub.trans ((DirectSum.decomposeLinearEquiv ℳ).symm_apply_apply s))
    (LinearMap.ext fun z ↦ by
      have hsub := LinearMap.congr_fun (symPos_subtype_comp_toModule R M) z
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hsub
      change (symAmbientToPos R M)
        ((DirectSum.decomposeLinearEquiv ℳ)
          ((SymmetricAlgebraPos R M).toSubmodule.subtype
            (DirectSum.toModule R {n : ℕ // 1 ≤ n} (SymmetricAlgebraPos R M)
              (symPosSummandInclusion R M) z))) = z
      rw [hsub]
      change (symAmbientToPos R M)
        ((DirectSum.decomposeLinearEquiv ℳ)
          ((DirectSum.decomposeLinearEquiv ℳ).symm (symPosToAmbient R M z))) = z
      rw [(DirectSum.decomposeLinearEquiv ℳ).apply_symm_apply]
      exact LinearMap.congr_fun (symAmbientToPos_comp_symPosToAmbient R M) z)

@[simp, grind =]
theorem coe_symmetricAlgebraPosGradedEquiv_lof (p : {n : ℕ // 1 ≤ n})
    (x : ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p.1)) :
    (symmetricAlgebraPosGradedEquiv R M (DirectSum.lof R _ _ p x) : SymmetricAlgebra R M) =
      x.1 := by
  change (DirectSum.toModule R {n : ℕ // 1 ≤ n} (SymmetricAlgebraPos R M)
    (symPosSummandInclusion R M) (DirectSum.lof R _ _ p x) : SymmetricAlgebra R M) = x.1
  rw [DirectSum.toModule_lof]
  rfl

end SymmetricAlgebraPos

/-! ### 8. Classical Poincaré–Birkhoff–Witt for $\mathcal{U}(L)$ and $\mathcal{U}^+(L)$ -/

section ClassicalPBW

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Degreewise PBW map from `S^p(L)` to `NonUnitalGradedPiece (filtrationPos R L) p` ($p \ge 1$). -/
noncomputable def pbwGradedPosPiece (p : {n : ℕ // 1 ≤ n}) :
    ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R L p.1) →ₗ[R]
      NonUnitalGradedPiece (filtrationPos R L) p :=
  (gradedPiecePosEquivUnital R L p).symm.toLinearMap.comp
    (TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousComponentMap R L p.1)

/-- Direct-sum assembly of `pbwGradedPosPiece R L` into $\mathrm{gr}(\mathcal{U}^+(L))$. -/
noncomputable def pbwGradedPosToGr :
    (⨁ p : {n : ℕ // 1 ≤ n},
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R L p.1)) →ₗ[R]
      AssociatedGradedNonUnital (filtrationPos R L) :=
  DirectSum.toModule R _ _ fun p ↦
    (DirectSum.lof R {n : ℕ // 1 ≤ n}
      (NonUnitalGradedPiece (filtrationPos R L)) p).comp (pbwGradedPosPiece R L p)

/-- Underlying `R`-linear map $S^+(L) \to \mathrm{gr}(\mathcal{U}^+(L))$ of `pbwGradedPosMap`. -/
noncomputable def pbwGradedPosLinear :
    SymmetricAlgebraPos R L →ₗ[R] AssociatedGradedNonUnital (filtrationPos R L) :=
  (pbwGradedPosToGr R L).comp (symmetricAlgebraPosGradedEquiv R L).symm.toLinearMap

@[simp, grind =]
theorem pbwGradedPosLinear_lof (p : {n : ℕ // 1 ≤ n})
    (x : ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R L p.1)) :
    pbwGradedPosLinear R L (symmetricAlgebraPosGradedEquiv R L (DirectSum.lof R _ _ p x)) =
      DirectSum.lof R _ _ p (pbwGradedPosPiece R L p x) := by
  change pbwGradedPosToGr R L ((symmetricAlgebraPosGradedEquiv R L).symm
    (symmetricAlgebraPosGradedEquiv R L (DirectSum.lof R _ _ p x))) = _
  rw [(symmetricAlgebraPosGradedEquiv R L).symm_apply_apply]
  simp only [pbwGradedPosToGr, DirectSum.toModule_lof, LinearMap.comp_apply]

theorem pbwGradedPosPiece_mul (p q : {n : ℕ // 1 ≤ n})
    (x : ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R L p.1))
    (y : ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R L q.1)) :
    pbwGradedPosPiece R L ⟨p.1 + q.1, le_trans p.2 (Nat.le_add_right p.1 q.1)⟩
        ⟨x.1 * y.1, SetLike.mul_mem_graded x.2 y.2⟩ =
      nonUnitalGradedPieceMul (filtrationPos R L) p q
        (pbwGradedPosPiece R L p x) (pbwGradedPosPiece R L q y) := by
  apply (gradedPiecePosEquivUnital R L
    ⟨p.1 + q.1, le_trans p.2 (Nat.le_add_right p.1 q.1)⟩).injective
  change gradedPiecePosEquivUnital R L _ ((gradedPiecePosEquivUnital R L _).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  set a := pbwGradedPosPiece R L p x
  set b := pbwGradedPosPiece R L q y
  have ha : gradedPiecePosEquivUnital R L p a =
      TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousComponentMap R L p.1 x :=
    (gradedPiecePosEquivUnital R L p).apply_symm_apply _
  have hb : gradedPiecePosEquivUnital R L q b =
      TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousComponentMap R L q.1 y :=
    (gradedPiecePosEquivUnital R L q).apply_symm_apply _
  obtain ⟨a₀, ha₀⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b₀, hb₀⟩ := Submodule.Quotient.mk_surjective _ b
  rw [← ha₀] at ha ⊢
  rw [← hb₀] at hb ⊢
  rw [nonUnitalGradedPieceMul_mk, gradedPiecePosEquivUnital_mk]
  have hprod_gr :
      TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedMap R L (x.1 * y.1) =
        DirectSum.of (TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece R L) (p.1 + q.1)
          (TauCeti.Algebra.wordFiltration.gradedMul _ p.1 q.1
            (gradedPiecePosEquivUnital R L p (Submodule.Quotient.mk a₀))
            (gradedPiecePosEquivUnital R L q (Submodule.Quotient.mk b₀))) := by
    rw [map_mul,
      TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedMap_apply_homogeneous R L p.1 x,
      TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedMap_apply_homogeneous R L q.1 y,
      ← ha, ← hb, DirectSum.of_mul_of, TauCeti.Algebra.wordFiltration.gradedGMul_mul]
  have hcomp :
      (TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedMap R L (x.1 * y.1)) (p.1 + q.1) =
        TauCeti.Algebra.wordFiltration.gradedMul _ p.1 q.1
          (gradedPiecePosEquivUnital R L p (Submodule.Quotient.mk a₀))
          (gradedPiecePosEquivUnital R L q (Submodule.Quotient.mk b₀)) := by
    rw [hprod_gr, DirectSum.of_eq_same]
  have hxy_comp :
      TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousComponentMap R L (p.1 + q.1)
        ⟨x.1 * y.1, SetLike.mul_mem_graded x.2 y.2⟩ =
        (TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedMap R L (x.1 * y.1))
          (p.1 + q.1) :=
    TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousComponentMap_apply R L (p.1 + q.1)
      ⟨x.1 * y.1, SetLike.mul_mem_graded x.2 y.2⟩
  rw [hxy_comp, hcomp, gradedPiecePosEquivUnital_mk, gradedPiecePosEquivUnital_mk,
    TauCeti.Algebra.wordFiltration.gradedMul_apply_mk]
  congr 1
  exact Subtype.ext (map_mul (toUnitalEnvelopingAlgHom R L) a₀.1 b₀.1).symm

theorem pbwGradedPosLinear_map_mul (s₁ s₂ : SymmetricAlgebraPos R L) :
    pbwGradedPosLinear R L (s₁ * s₂) =
      pbwGradedPosLinear R L s₁ * pbwGradedPosLinear R L s₂ := by
  classical
  set z₁ := (symmetricAlgebraPosGradedEquiv R L).symm s₁
  set z₂ := (symmetricAlgebraPosGradedEquiv R L).symm s₂
  have hs₁ : s₁ = symmetricAlgebraPosGradedEquiv R L z₁ :=
    ((symmetricAlgebraPosGradedEquiv R L).apply_symm_apply s₁).symm
  have hs₂ : s₂ = symmetricAlgebraPosGradedEquiv R L z₂ :=
    ((symmetricAlgebraPosGradedEquiv R L).apply_symm_apply s₂).symm
  rw [hs₁, hs₂]
  induction z₁ using DirectSum.induction_on with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ => simp only [map_add, add_mul, hu₁, hu₂]
  | of p x =>
    induction z₂ using DirectSum.induction_on with
    | zero => simp
    | add v₁ v₂ hv₁ hv₂ => simp only [map_add, mul_add, hv₁, hv₂]
    | of q y =>
      have hxy :
          symmetricAlgebraPosGradedEquiv R L (DirectSum.of _ p x) *
            symmetricAlgebraPosGradedEquiv R L (DirectSum.of _ q y) =
          symmetricAlgebraPosGradedEquiv R L
            (DirectSum.lof R _ _ ⟨p.1 + q.1, le_trans p.2 (Nat.le_add_right p.1 q.1)⟩
              ⟨x.1 * y.1, SetLike.mul_mem_graded x.2 y.2⟩) := by
        apply Subtype.ext
        rw [ ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R,
          MulMemClass.coe_mul, coe_symmetricAlgebraPosGradedEquiv_lof,
          coe_symmetricAlgebraPosGradedEquiv_lof, coe_symmetricAlgebraPosGradedEquiv_lof]
      rw [hxy, ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R,
        pbwGradedPosLinear_lof, pbwGradedPosLinear_lof, pbwGradedPosLinear_lof,
        associatedGradedNonUnital_lof_mul_lof, pbwGradedPosPiece_mul]

/-- Canonical nonunital `R`-algebra homomorphism $S^+(L) \to \mathrm{gr}(\mathcal{U}^+(L))$
assembling the degreewise PBW maps `pbwGradedPosPiece R L p` for $p \ge 1$. -/
noncomputable def pbwGradedPosMap :
    SymmetricAlgebraPos R L →ₙₐ[R] AssociatedGradedNonUnital (filtrationPos R L) where
  toFun := pbwGradedPosLinear R L
  map_smul' := map_smul (pbwGradedPosLinear R L)
  map_zero' := map_zero (pbwGradedPosLinear R L)
  map_add' := map_add (pbwGradedPosLinear R L)
  map_mul' := pbwGradedPosLinear_map_mul R L

@[simp, grind =]
theorem pbwGradedPosMap_lof (p : {n : ℕ // 1 ≤ n})
    (x : ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R L p.1)) :
    pbwGradedPosMap R L (symmetricAlgebraPosGradedEquiv R L (DirectSum.lof R _ _ p x)) =
      DirectSum.lof R _ _ p (pbwGradedPosPiece R L p x) :=
  pbwGradedPosLinear_lof R L p x

theorem pbwGradedPosMap_surjective :
    Function.Surjective (pbwGradedPosMap R L) := by
  intro z
  classical
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add u v hu hv =>
    rcases hu with ⟨a, rfl⟩
    rcases hv with ⟨b, rfl⟩
    exact ⟨a + b, map_add _ a b⟩
  | of p q =>
    obtain ⟨x, hx⟩ := TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousComponentMap_surjective
      R L p.1 (gradedPiecePosEquivUnital R L p q)
    refine ⟨symmetricAlgebraPosGradedEquiv R L (DirectSum.lof R _ _ p x), ?_⟩
    rw [pbwGradedPosMap_lof, pbwGradedPosPiece, LinearMap.comp_apply, LinearEquiv.coe_coe,
      hx, LinearEquiv.symm_apply_apply, DirectSum.lof_eq_of]

/-- **Classical PBW Theorem, Part (a.1) — Injectivity of $\iota_L : L \to \mathcal{U}(L)$**:
when $L$ is free as an `R`-module, the canonical Lie algebra map
`UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ U(L)` is injective. -/
theorem pbw_ι_injective [Module.Free R L] :
    Function.Injective (UniversalEnvelopingAlgebra.ι R : L → UniversalEnvelopingAlgebra R L) :=
  TauCeti.UniversalEnvelopingAlgebra.ι_injective R L

/-- **Classical PBW Theorem, Part (a.2) — Injectivity of $\iota_0 : L \to \mathcal{U}^+(L)$**:
when $L$ is free as an `R`-module, the canonical Lie algebra morphism
`ιPos R L : L →ₗ⁅R⁆ CommutatorRing (NonUnitalUniversalEnveloping R L)` (and `ιPosLinear R L`) is
injective. -/
theorem ιPosLinear_injective [Module.Free R L] :
    Function.Injective (ιPosLinear R L) := by
  intro x y hxy
  apply pbw_ι_injective R L
  simpa only [toUnitalEnvelopingAlgHom_ιPosLinear] using
    congrArg (toUnitalEnvelopingAlgHom R L) hxy

theorem ιPos_injective [Module.Free R L] :
    Function.Injective (ιPos R L) :=
  ιPosLinear_injective R L

/-- **Classical PBW Theorem, Part (b.1) — Unital Associated Graded Isomorphism
$S(L) \simeq \mathrm{gr}(\mathcal{U}(L))$**: when $L$ is free over $R$, the symmetric algebra
`SymmetricAlgebra R L` is canonically isomorphic as a unital `R`-algebra to
`PBWAssociatedGraded R L`. -/
noncomputable def pbw_sym_equiv_gr [Module.Free R L] :
    SymmetricAlgebra R L ≃ₐ[R] TauCeti.UniversalEnvelopingAlgebra.PBWAssociatedGraded R L :=
  TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedEquiv R L

/-- **Classical PBW Theorem, Part (b.2) — Ordered Monomial Basis of $\mathcal{U}(L)$**:
for any linearly ordered `R`-basis `b : Module.Basis ι R L`, the ordered monomials `b.pbwBasis`
(indexed by `ι →₀ ℕ`, with `0` mapping to `1` and positive-degree exponents mapping to ordered
products of canonical generators) form an `R`-basis of `UniversalEnvelopingAlgebra R L`. -/
noncomputable def pbw_basis_unital {ι : Type w} [LinearOrder ι] (b : Module.Basis ι R L) :
    Module.Basis (ι →₀ ℕ) R (UniversalEnvelopingAlgebra R L) :=
  b.pbwBasis

/-- **Classical PBW Theorem, Part (c.1) — Nonunital Associated Graded Isomorphism
$S^+(L) \simeq \mathrm{gr}(\mathcal{U}^+(L))$**: when $L$ is free as an `R`-module, the positive
symmetric algebra $S^+(L) = \bigoplus_{p \ge 1} S^p(L)$ is canonically isomorphic as a nonunital
`R`-algebra to $\mathrm{gr}(\mathcal{U}^+(L), F)$. -/
noncomputable def pbwGradedPosEquiv [Module.Free R L] :
    SymmetricAlgebraPos R L ≃ₙₐ[R] AssociatedGradedNonUnital (filtrationPos R L) :=
  nonUnitalAlgEquivOfBijective (pbwGradedPosMap R L)
    ⟨by
      have hinj_lin : Function.Injective (pbwGradedPosToGr R L) := by
        have hmap_eq :
            ⇑(pbwGradedPosToGr R L) =
              DirectSum.map fun p : {n : ℕ // 1 ≤ n} ↦
                (pbwGradedPosPiece R L p).toAddMonoidHom := by
          funext z
          classical
          induction z using DirectSum.induction_on with
          | zero => simp
          | add u v hu hv => rw [map_add, map_add, hu, hv]
          | of p x =>
            rw [← DirectSum.lof_eq_of R, pbwGradedPosToGr, DirectSum.toModule_lof,
              LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.map_of]
            rfl
        rw [hmap_eq, DirectSum.map_injective]
        intro p
        exact (gradedPiecePosEquivUnital R L p).symm.injective.comp
          (TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousComponentMap_injective R L p.1)
      exact hinj_lin.comp (symmetricAlgebraPosGradedEquiv R L).symm.injective,
     pbwGradedPosMap_surjective R L⟩

section BasisPos

variable {R L}
variable {ι : Type w} [LinearOrder ι]

/-- Ordered nonempty word `(n.toMultiset.sort (· ≤ ·)).map b` associated to a nonzero exponent
vector `n : {n : ι →₀ ℕ // n ≠ 0}` is nonempty. -/
theorem pbwPosWord_ne_nil (b : Module.Basis ι R L) (n : {n : ι →₀ ℕ // n ≠ 0}) :
    (n.1.toMultiset.sort (· ≤ ·)).map b ≠ [] := by
  intro h
  have hlen : ((n.1.toMultiset.sort (· ≤ ·)).map b).length = 0 := by rw [h]; rfl
  rw [List.length_map, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree,
    Finsupp.degree_eq_zero_iff] at hlen
  exact n.2 hlen

/-- Nonempty ordered PBW monomial in $\mathcal{U}^+(L)$ attached to a nonzero finitely supported
exponent `n : {n : ι →₀ ℕ // n ≠ 0}`, defined directly as the nonempty product of
`ιPosLinear R L (b i)` along the sorted multiset of `n`. -/
noncomputable def pbwPosMonomial (b : Module.Basis ι R L) (n : {n : ι →₀ ℕ // n ≠ 0}) :
    NonUnitalUniversalEnveloping R L :=
  nonEmptyProd
    (((n.1.toMultiset.sort (· ≤ ·)).map b).map (ιPosLinear R L))
    (by simpa using pbwPosWord_ne_nil b n)

/-- Under the canonical inclusion $\mathcal{U}^+(L) \hookrightarrow \mathcal{U}(L)$, the nonempty
ordered PBW monomial `pbwPosMonomial b n` maps to `b.pbwBasis n.1`. -/
@[grind =]
theorem toUnitalEnvelopingAlgHom_pbwPosMonomial (b : Module.Basis ι R L)
    (n : {n : ι →₀ ℕ // n ≠ 0}) :
    toUnitalEnvelopingAlgHom R L (pbwPosMonomial b n) = b.pbwBasis n.1 := by
  rw [pbwPosMonomial, map_nonEmptyProd, nonEmptyProd_eq_prod, b.pbwBasis_apply,
    TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_def]
  congr 1
  simp only [List.map_map, Function.comp_def, toUnitalEnvelopingAlgHom_ιPosLinear]

/-- Each positive-degree PBW monomial `b.pbwBasis n` (`n ≠ 0`) belongs to the augmentation ideal
$\ker(\varepsilon) \subseteq \mathcal{U}(L)$. -/
theorem pbwBasis_mem_augmentation_of_ne_zero (b : Module.Basis ι R L) {n : ι →₀ ℕ} (hn : n ≠ 0) :
    b.pbwBasis n ∈ AugmentationSubalgebra R L := by
  rw [← toUnitalEnvelopingAlgHom_pbwPosMonomial b ⟨n, hn⟩]
  exact (toAugmentationAlgHom R L (pbwPosMonomial b ⟨n, hn⟩)).2

theorem linearIndependent_pbwPosMonomial (b : Module.Basis ι R L) :
    LinearIndependent R (pbwPosMonomial b) := by
  have hcomp :
      LinearMap.ofClass (toUnitalEnvelopingAlgHom R L) ∘ pbwPosMonomial b =
        fun n : {n : ι →₀ ℕ // n ≠ 0} ↦ b.pbwBasis n.1 := by
    funext n
    exact toUnitalEnvelopingAlgHom_pbwPosMonomial b n
  exact LinearIndependent.of_comp (LinearMap.ofClass (toUnitalEnvelopingAlgHom R L))
    (hcomp.symm ▸ b.pbwBasis.linearIndependent.comp Subtype.val Subtype.val_injective)

theorem span_range_pbwPosMonomial (b : Module.Basis ι R L) :
    Submodule.span R (Set.range (pbwPosMonomial b)) = ⊤ := by
  rw [eq_top_iff]
  rintro u -
  set a : UniversalEnvelopingAlgebra R L := toUnitalEnvelopingAlgHom R L u
  have ha_counit : Coalgebra.counit (R := R) a = 0 :=
    (mem_augmentationSubalgebra_iff R L).mp (toAugmentationAlgHom R L u).2
  have hrepr : (b.pbwBasis.repr a).sum (fun n r ↦ r • b.pbwBasis n) = a :=
    b.pbwBasis.linearCombination_repr a
  have hcounit_basis : ∀ n : ι →₀ ℕ, n ≠ 0 → Coalgebra.counit (R := R) (b.pbwBasis n) = 0 := by
    intro n hn
    exact (mem_augmentationSubalgebra_iff R L).mp (pbwBasis_mem_augmentation_of_ne_zero b hn)
  have hrepr0 : b.pbwBasis.repr a 0 = 0 := by
    have hc := congrArg (Bialgebra.counitAlgHom R (UniversalEnvelopingAlgebra R L)) hrepr
    rw [Finsupp.sum, map_sum, Bialgebra.counitAlgHom_apply, ha_counit] at hc
    classical
    have hsum :
        (∑ n ∈ (b.pbwBasis.repr a).support,
          (Bialgebra.counitAlgHom R (UniversalEnvelopingAlgebra R L))
            ((b.pbwBasis.repr a n) • b.pbwBasis n)) =
          b.pbwBasis.repr a 0 := by
      by_cases h0 : (0 : ι →₀ ℕ) ∈ (b.pbwBasis.repr a).support
      · rw [Finset.sum_eq_single 0]
        · simp [Bialgebra.counitAlgHom_apply]
        · intro n _ hn0
          rw [map_smul, Bialgebra.counitAlgHom_apply, hcounit_basis n hn0, smul_zero]
        · intro h0'
          exact absurd h0 h0'
      · rw [Finset.sum_eq_zero]
        · exact (Finsupp.notMem_support_iff.mp h0).symm
        · intro n hn
          have hn0 : n ≠ 0 := fun h ↦ h0 (h ▸ hn)
          rw [map_smul, Bialgebra.counitAlgHom_apply, hcounit_basis n hn0, smul_zero]
    exact hsum.symm.trans hc
  classical
  have hu_eq :
      u = ∑ n ∈ (b.pbwBasis.repr a).support.attach,
        if hn : n.1 ≠ 0 then (b.pbwBasis.repr a n.1) • pbwPosMonomial b ⟨n.1, hn⟩ else 0 := by
    apply toUnitalEnvelopingAlgHom_injective R L
    rw [map_sum]
    conv_lhs => change a; rw [← hrepr, Finsupp.sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun ⟨n, hn_supp⟩ _ ↦ ?_
    by_cases hn : n = 0
    · subst hn
      exact absurd hrepr0 (Finsupp.mem_support_iff.mp hn_supp)
    · have hdite :
          (if h : n ≠ 0 then (b.pbwBasis.repr a n) • pbwPosMonomial b ⟨n, h⟩ else 0) =
            (b.pbwBasis.repr a n) • pbwPosMonomial b ⟨n, hn⟩ := by
        split_ifs with h
        · rfl
        · exact absurd hn h
      rw [hdite, map_smul, toUnitalEnvelopingAlgHom_pbwPosMonomial]
  rw [hu_eq]
  refine Submodule.sum_mem _ fun ⟨n, _⟩ _ ↦ ?_
  split_ifs with hn
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩)
  · exact zero_mem _

/-- **Classical PBW Theorem, Part (c.2) — Ordered Nonempty Monomial Basis of $\mathcal{U}^+(L)$**:
for any linearly ordered `R`-basis `b : Module.Basis ι R L`, the nonempty ordered monomials
`pbwPosMonomial b` indexed by `{n : ι →₀ ℕ // n ≠ 0}` form an `R`-basis of
$\mathcal{U}^+(L)$. -/
noncomputable def pbwBasisPos (b : Module.Basis ι R L) :
    Module.Basis {n : ι →₀ ℕ // n ≠ 0} R (NonUnitalUniversalEnveloping R L) :=
  Module.Basis.mk (linearIndependent_pbwPosMonomial b) (span_range_pbwPosMonomial b).ge

@[simp, grind =]
theorem pbwBasisPos_apply (b : Module.Basis ι R L) (n : {n : ι →₀ ℕ // n ≠ 0}) :
    pbwBasisPos b n = pbwPosMonomial b n :=
  Module.Basis.mk_apply _ _ n

/-- **Adaptation of `pbwBasisPos` to the nonunital PBW filtration**: for every $p \ge 0$, the
$p$-th filtration step `filtrationPosSubmodule R L p` is spanned by the basis vectors
`pbwBasisPos b n` of total degree `1 ≤ n.1.degree ≤ p`. -/
theorem span_image_pbwBasisPos_eq_filtrationPos (b : Module.Basis ι R L) (p : ℕ) :
    Submodule.span R (pbwBasisPos b '' {n : {n : ι →₀ ℕ // n ≠ 0} | n.1.degree ≤ p}) =
      filtrationPosSubmodule R L p := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨n, hn_deg, rfl⟩
    rw [Set.mem_ofPred_eq] at hn_deg
    rw [pbwBasisPos_apply, pbwPosMonomial]
    have hlen : ((n.1.toMultiset.sort (· ≤ ·)).map b).length ≤ p := by
      rwa [List.length_map, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree]
    exact nonEmptyProd_ιPosLinear_mem_filtrationPosSubmodule R L _ (pbwPosWord_ne_nil b n) hlen
  · intro u hu
    have ha_filt : toUnitalEnvelopingAlgHom R L u ∈
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L p :=
      (toUnitalEnvelopingAlgHom_mem_pbwFiltration_iff R L u).mpr hu
    have hdeg := (b.mem_pbwFiltration_iff_pbwBasis_repr).mp ha_filt
    have hrepr_u : ((pbwBasisPos b).repr u).sum (fun n r ↦ r • pbwBasisPos b n) = u :=
      (pbwBasisPos b).linearCombination_repr u
    rw [← hrepr_u, Finsupp.sum]
    refine Submodule.sum_mem _ fun n hn_supp ↦ ?_
    have hn_u : n.1 ∈ (b.pbwBasis.repr (toUnitalEnvelopingAlgHom R L u)).support := by
      have heq_repr :
          b.pbwBasis.repr (toUnitalEnvelopingAlgHom R L u) n.1 = (pbwBasisPos b).repr u n := by
        have hmap_u :
            toUnitalEnvelopingAlgHom R L u =
              ((pbwBasisPos b).repr u).sum fun m r ↦ r • b.pbwBasis m.1 := by
          conv_lhs =>
            rw [← (pbwBasisPos b).linearCombination_repr u]
            change ((pbwBasisPos b).repr u).sum (fun m r ↦ r • pbwBasisPos b m) |>
              toUnitalEnvelopingAlgHom R L
          rw [Finsupp.sum, map_sum, Finsupp.sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_smul, pbwBasisPos_apply, toUnitalEnvelopingAlgHom_pbwPosMonomial]
        have heval_sum :
            ∀ (S : Finset {m : ι →₀ ℕ // m ≠ 0}) (f : {m : ι →₀ ℕ // m ≠ 0} → (ι →₀ ℕ) →₀ R),
              (∑ m ∈ S, f m) n.1 = ∑ m ∈ S, f m n.1 := by
          intro S f
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
        rw [hmap_u, Finsupp.sum, map_sum, heval_sum]
        classical
        rw [Finset.sum_eq_single n]
        · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single_one,
            Finsupp.single_eq_same]
        · intro m _ hmn
          have hval : m.1 ≠ n.1 := fun h ↦ hmn (Subtype.ext h)
          rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single_one,
            Finsupp.single_eq_of_ne hval.symm]
        · intro hn'
          exact absurd hn_supp hn'
      rw [Finsupp.mem_support_iff, heq_repr]
      exact Finsupp.mem_support_iff.mp hn_supp
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨n, hdeg n.1 hn_u, rfl⟩)

end BasisPos

end ClassicalPBW

end Papers.arxiv_2609_23522
