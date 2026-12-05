module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Bouarroudj, Jiefeng Liu, Liwen
   Zhang, "Hyper relative differential operators on Lie algebras", arXiv:2604.18927,
   https://arxiv.org/abs/2604.18927v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18927.Basic

/-!
# KD-Structures, DN-Structures, and Dual-Nijenhuis Pairs

Formalization of Section 3.1 and the first part of Section 3.2 of Sofiane Bouarroudj, Jiefeng Liu,
and Liwen Zhang, *Hyper relative differential operators on Lie algebras*, `arXiv:2604.18927v1`:

1. **KD-structures and DN-structures**: `IsKDStructure` and `IsDNStructure`, basic closure
   properties, powers and linear combinations of powers of a Nijenhuis operator
   (`IsNijenhuisOp.pow`, `IsNijenhuisOp.linearCombo_pow`), the DN-hierarchy
   (`IsDNStructure.isRelativeDiffOp_comp_pow`, `IsDNStructure.pow`), the equivalence between
   invertible DN-structures and KD-structures (`isDNStructure_iff_isKDStructure`), and the
   hyper-RDO KD- and DN-structures $(T_i, d_k)$ and $(d_i, N_k)$ for $i \neq k \in \mathbb{Z}_3$.
2. **Dual-Nijenhuis pairs and deformed representations**: `IsDualNijenhuisPair`, arbitrary linear
   combinations of powers (`IsDualNijenhuisPair.pow_linearCombo`), the deformed action
   `dualNijAction`, and the Lie module structure `DualNijModule N S` over the deformed Lie algebra
   $(L, [\cdot, \cdot]_N)$.

## Main declarations

- `Papers.arxiv_2604_18927.IsKDStructure`, `Papers.arxiv_2604_18927.IsDNStructure`,
  `Papers.arxiv_2604_18927.IsNijenhuisOp.pow`,
  `Papers.arxiv_2604_18927.IsNijenhuisOp.linearCombo_pow`,
  `Papers.arxiv_2604_18927.IsDNStructure.isRelativeDiffOp_comp_pow`,
  `Papers.arxiv_2604_18927.IsDNStructure.pow`,
  `Papers.arxiv_2604_18927.IsDNStructure.toKDStructure`,
  `Papers.arxiv_2604_18927.IsKDStructure.toDNStructure`,
  `Papers.arxiv_2604_18927.isDNStructure_iff_isKDStructure`,
  `Papers.arxiv_2604_18927.IsHyperRDO.isKDStructure_of_ne`,
  `Papers.arxiv_2604_18927.IsHyperRDO.isDNStructure_of_ne`
- `Papers.arxiv_2604_18927.IsDualNijenhuisPair`,
  `Papers.arxiv_2604_18927.IsDualNijenhuisPair.pow_linearCombo`,
  `Papers.arxiv_2604_18927.dualNijAction`,
  `Papers.arxiv_2604_18927.DualNijModule`,
  `Papers.arxiv_2604_18927.IsDualNijenhuisPair.dualNijLieRingModule`,
  `Papers.arxiv_2604_18927.IsDualNijenhuisPair.dualNijLieModule`

## Source correspondence

Formalizes Section 3.1 and the beginning of Section 3.2 of
`Hyper-differential-operators0120-2.tex` (`arXiv:2604.18927v1`) in
standard Lean axioms over arbitrary commutative rings:
- KD-structures and `pro:hyper-KD` (`IsHyperRDO.isKDStructure_of_ne`)
- DN-structures, Nijenhuis powers, DN-hierarchy, `pro:hyper-KD-DN`, and `col:hyper-DN`
- Dual-Nijenhuis pairs and the deformed representation `ϱ` (`DualNijModule`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_18927

open PaperLib

private lemma zmod3_sub_one_ne_self_dn (i : ZMod 3) : i - 1 ≠ i := by
  have h : ∀ a : ZMod 3, a - 1 ≠ a := by decide
  exact h i

private lemma zmod3_add_one_ne_self_dn (i : ZMod 3) : i + 1 ≠ i := by
  have h : ∀ a : ZMod 3, a + 1 ≠ a := by decide
  exact h i

private lemma zmod3_ne_cases_dn {i j : ZMod 3} (hij : i ≠ j) : j = i + 1 ∨ j = i - 1 := by
  have h : ∀ a b : ZMod 3, a ≠ b → b = a + 1 ∨ b = a - 1 := by decide
  exact h i j hij

private lemma zmod3_sub_one_ne_add_one_dn (i : ZMod 3) : i - 1 ≠ i + 1 := by
  have h : ∀ a : ZMod 3, a - 1 ≠ a + 1 := by decide
  exact h i

private lemma zmod3_add_one_add_one_dn (i : ZMod 3) : i + 1 + 1 = i - 1 := by
  fin_cases i <;> decide

private lemma end_pow_succ_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A : Module.End R M) (k : ℕ) (x : M) : (A ^ (k + 1)) x = A ((A ^ k) x) := by
  rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]

private lemma end_pow_apply_map {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A : Module.End R M) (k : ℕ) (x : M) : (A ^ k) (A x) = (A ^ (k + 1)) x := by
  rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]

private lemma end_pow_add_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A : Module.End R M) (k l : ℕ) (x : M) : (A ^ (k + l)) x = (A ^ k) ((A ^ l) x) := by
  rw [pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply]

/-! ### 1. KD-Structures and DN-Structures -/

section KDDefs

variable {R L V : Type*} [CommRing R] [LieRing L] [Module R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- A pair $(T, d)$ of a Kupershmidt $\mathcal{O}$-operator $T : V \to L$ and a relative
differential operator $d : L \to V$ is a *KD-structure* if $d \circ T \circ d$ is also a
relative differential operator. -/
def IsKDStructure (T : V →ₗ[R] L) (d : L →ₗ[R] V) : Prop :=
  LieModule.IsKupershmidtOOperator T ∧ IsRelativeDiffOp d ∧ IsRelativeDiffOp (d ∘ₗ (T ∘ₗ d))

/-- Definitional unfolding of `IsKDStructure`. -/
theorem isKDStructure_def (T : V →ₗ[R] L) (d : L →ₗ[R] V) :
    IsKDStructure T d =
      (LieModule.IsKupershmidtOOperator T ∧ IsRelativeDiffOp d ∧
        IsRelativeDiffOp (d ∘ₗ (T ∘ₗ d))) := rfl

/-- Pointwise characterization of `IsKDStructure`. -/
@[simp, grind =]
theorem isKDStructure_iff {T : V →ₗ[R] L} {d : L →ₗ[R] V} :
    IsKDStructure T d ↔
      LieModule.IsKupershmidtOOperator T ∧ IsRelativeDiffOp d ∧
        IsRelativeDiffOp (d ∘ₗ (T ∘ₗ d)) := Iff.rfl

/-- Projection to the $\mathcal{O}$-operator hypothesis of a KD-structure. -/
theorem IsKDStructure.isKupershmidtOOperator {T : V →ₗ[R] L} {d : L →ₗ[R] V}
    (h : IsKDStructure T d) : LieModule.IsKupershmidtOOperator T := h.1

/-- Projection to the relative differential operator hypothesis of a KD-structure. -/
theorem IsKDStructure.isRelativeDiffOp {T : V →ₗ[R] L} {d : L →ₗ[R] V}
    (h : IsKDStructure T d) : IsRelativeDiffOp d := h.2.1

/-- Projection to the composite relative differential operator $d \circ T \circ d$. -/
theorem IsKDStructure.isRelativeDiffOp_comp {T : V →ₗ[R] L} {d : L →ₗ[R] V}
    (h : IsKDStructure T d) : IsRelativeDiffOp (d ∘ₗ (T ∘ₗ d)) := h.2.2

/-- Negating the $\mathcal{O}$-operator preserves KD-structures. -/
theorem IsKDStructure.neg_left {T : V →ₗ[R] L} {d : L →ₗ[R] V} (h : IsKDStructure T d) :
    IsKDStructure (-T) d := by
  refine ⟨h.1.neg, h.2.1, ?_⟩
  simpa only [LinearMap.neg_comp, LinearMap.comp_neg] using h.2.2.neg

/-- Negating the relative differential operator preserves KD-structures. -/
theorem IsKDStructure.neg_right {T : V →ₗ[R] L} {d : L →ₗ[R] V} (h : IsKDStructure T d) :
    IsKDStructure T (-d) := by
  refine ⟨h.1, h.2.1.neg, ?_⟩
  simpa only [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg] using h.2.2

end KDDefs

section DNDefs

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- A pair $(d, N)$ of a relative differential operator $d : L \to V$ and a Nijenhuis operator
$N : L \to L$ is a *DN-structure* if $d \circ N$ is also a relative differential operator. -/
def IsDNStructure (d : L →ₗ[R] V) (N : Module.End R L) : Prop :=
  IsRelativeDiffOp d ∧ IsNijenhuisOp N ∧ IsRelativeDiffOp (d ∘ₗ N)

/-- Definitional unfolding of `IsDNStructure`. -/
theorem isDNStructure_def (d : L →ₗ[R] V) (N : Module.End R L) :
    IsDNStructure d N = (IsRelativeDiffOp d ∧ IsNijenhuisOp N ∧ IsRelativeDiffOp (d ∘ₗ N)) := rfl

/-- Pointwise characterization of `IsDNStructure`. -/
@[simp, grind =]
theorem isDNStructure_iff {d : L →ₗ[R] V} {N : Module.End R L} :
    IsDNStructure d N ↔ IsRelativeDiffOp d ∧ IsNijenhuisOp N ∧ IsRelativeDiffOp (d ∘ₗ N) := Iff.rfl

/-- Projection to the relative differential operator hypothesis of a DN-structure. -/
theorem IsDNStructure.isRelativeDiffOp {d : L →ₗ[R] V} {N : Module.End R L}
    (h : IsDNStructure d N) : IsRelativeDiffOp d := h.1

/-- Projection to the Nijenhuis operator hypothesis of a DN-structure. -/
theorem IsDNStructure.isNijenhuisOp {d : L →ₗ[R] V} {N : Module.End R L}
    (h : IsDNStructure d N) : IsNijenhuisOp N := h.2.1

/-- Projection to the composite relative differential operator $d \circ N$. -/
theorem IsDNStructure.isRelativeDiffOp_comp {d : L →ₗ[R] V} {N : Module.End R L}
    (h : IsDNStructure d N) : IsRelativeDiffOp (d ∘ₗ N) := h.2.2

/-- Negating the relative differential operator preserves DN-structures. -/
theorem IsDNStructure.neg_left {d : L →ₗ[R] V} {N : Module.End R L} (h : IsDNStructure d N) :
    IsDNStructure (-d) N := by
  refine ⟨h.1.neg, h.2.1, ?_⟩
  simpa only [LinearMap.neg_comp] using h.2.2.neg

/-- Negating the Nijenhuis operator preserves DN-structures. -/
theorem IsDNStructure.neg_right {d : L →ₗ[R] V} {N : Module.End R L} (h : IsDNStructure d N) :
    IsDNStructure d (-N) := by
  refine ⟨h.1, h.2.1.neg, ?_⟩
  simpa only [LinearMap.comp_neg] using h.2.2.neg

end DNDefs

/-! ### 2. Powers and Linear Combinations of Nijenhuis Operators -/

section NijenhuisPowers

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private def leftSlotOp (N : Module.End R L) : Module.End R (L →ₗ[R] L →ₗ[R] L) where
  toFun B := B.compl₁₂ N LinearMap.id
  map_add' _ _ := LinearMap.ext₂ fun _ _ ↦ rfl
  map_smul' _ _ := LinearMap.ext₂ fun _ _ ↦ rfl

private def rightSlotOp (N : Module.End R L) : Module.End R (L →ₗ[R] L →ₗ[R] L) where
  toFun B := B.compl₁₂ LinearMap.id N
  map_add' _ _ := LinearMap.ext₂ fun _ _ ↦ rfl
  map_smul' _ _ := LinearMap.ext₂ fun _ _ ↦ rfl

private def outSlotOp (N : Module.End R L) : Module.End R (L →ₗ[R] L →ₗ[R] L) where
  toFun B := B.compr₂ N
  map_add' _ _ := LinearMap.ext₂ fun _ _ ↦ map_add N _ _
  map_smul' _ _ := LinearMap.ext₂ fun _ _ ↦ map_smul N _ _

private lemma leftSlotOp_apply (N : Module.End R L) (B : L →ₗ[R] L →ₗ[R] L) (x y : L) :
    leftSlotOp N B x y = B (N x) y := rfl

private lemma rightSlotOp_apply (N : Module.End R L) (B : L →ₗ[R] L →ₗ[R] L) (x y : L) :
    rightSlotOp N B x y = B x (N y) := rfl

private lemma outSlotOp_apply (N : Module.End R L) (B : L →ₗ[R] L →ₗ[R] L) (x y : L) :
    outSlotOp N B x y = N (B x y) := rfl

private lemma leftSlotOp_pow_apply (N : Module.End R L) (k : ℕ) (B : L →ₗ[R] L →ₗ[R] L)
    (x y : L) : ((leftSlotOp N ^ k) B) x y = B ((N ^ k) x) y := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [end_pow_succ_apply, leftSlotOp_apply, ih, end_pow_apply_map]

private lemma rightSlotOp_pow_apply (N : Module.End R L) (k : ℕ) (B : L →ₗ[R] L →ₗ[R] L)
    (x y : L) : ((rightSlotOp N ^ k) B) x y = B x ((N ^ k) y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [end_pow_succ_apply, rightSlotOp_apply, ih, end_pow_apply_map]

private lemma outSlotOp_pow_apply (N : Module.End R L) (k : ℕ) (B : L →ₗ[R] L →ₗ[R] L)
    (x y : L) : ((outSlotOp N ^ k) B) x y = (N ^ k) (B x y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [end_pow_succ_apply, outSlotOp_apply, ih, end_pow_succ_apply]

private lemma leftSlotOp_comm_outSlotOp (N : Module.End R L) :
    (leftSlotOp N).comp (outSlotOp N) = (outSlotOp N).comp (leftSlotOp N) :=
  LinearMap.ext fun _ ↦ LinearMap.ext₂ fun _ _ ↦ rfl

private lemma rightSlotOp_comm_outSlotOp (N : Module.End R L) :
    (rightSlotOp N).comp (outSlotOp N) = (outSlotOp N).comp (rightSlotOp N) :=
  LinearMap.ext fun _ ↦ LinearMap.ext₂ fun _ _ ↦ rfl

private lemma pow_eq_of_comm {M : Type*} [AddCommGroup M] [Module R M]
    {A B : Module.End R M} (hcomm : A.comp B = B.comp A) {y : M} (hy : A y = B y) (k : ℕ) :
    (A ^ k) y = (B ^ k) y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hcomp : A ((B ^ k) y) = (B ^ k) (A y) :=
      (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hcomm.symm k) y).symm
    rw [end_pow_succ_apply, ih, hcomp, hy, end_pow_apply_map]

private lemma nijenhuis_mixed_pow {N : Module.End R L} (hN : IsNijenhuisOp N) (k l : ℕ)
    (x y : L) :
    ⁅(N ^ k) x, (N ^ l) y⁆ =
      (N ^ l) ⁅(N ^ k) x, y⁆ + (N ^ k) ⁅x, (N ^ l) y⁆ - (N ^ k) ((N ^ l) ⁅x, y⁆) := by
  let P₁ := leftSlotOp N
  let P₂ := rightSlotOp N
  let Q := outSlotOp N
  let B := LieAlgebra.lieBracket R L
  have h1 : P₁ ((P₂ - Q) B) = Q ((P₂ - Q) B) := by
    ext a b
    simp only [P₁, P₂, Q, B, LinearMap.sub_apply, leftSlotOp_apply, rightSlotOp_apply,
      outSlotOp_apply, LieAlgebra.lieBracket_apply]
    have hNt := isNijenhuisOp_iff.mp hN a b
    rw [map_sub, map_add] at hNt
    apply sub_eq_zero.mp
    calc ⁅N a, N b⁆ - N ⁅N a, b⁆ - N (⁅a, N b⁆ - N ⁅a, b⁆)
        = ⁅N a, N b⁆ - (N ⁅N a, b⁆ + N ⁅a, N b⁆ - N (N ⁅a, b⁆)) := by rw [map_sub]; abel
      _ = 0 := sub_eq_zero.mpr hNt
  have hk_sub : (P₁ ^ k - Q ^ k) ((P₂ - Q) B) = 0 := by
    rw [LinearMap.sub_apply, pow_eq_of_comm (leftSlotOp_comm_outSlotOp N) h1 k, sub_self]
  have hcomm_p : P₂.comp (P₁ ^ k - Q ^ k) = (P₁ ^ k - Q ^ k).comp P₂ := by
    ext C a b
    simp only [P₁, P₂, Q, LinearMap.comp_apply, LinearMap.sub_apply, rightSlotOp_apply,
      leftSlotOp_pow_apply, outSlotOp_pow_apply]
  have hcomm_q : Q.comp (P₁ ^ k - Q ^ k) = (P₁ ^ k - Q ^ k).comp Q := by
    ext C a b
    simp only [P₁, Q, LinearMap.comp_apply, LinearMap.sub_apply, outSlotOp_apply,
      leftSlotOp_pow_apply, outSlotOp_pow_apply, ← end_pow_succ_apply, ← end_pow_apply_map,
      map_sub]
  have h2 : P₂ ((P₁ ^ k - Q ^ k) B) = Q ((P₁ ^ k - Q ^ k) B) := by
    apply sub_eq_zero.mp
    calc P₂ ((P₁ ^ k - Q ^ k) B) - Q ((P₁ ^ k - Q ^ k) B)
        = (P₂ ∘ₗ (P₁ ^ k - Q ^ k)) B - (Q ∘ₗ (P₁ ^ k - Q ^ k)) B := rfl
      _ = ((P₁ ^ k - Q ^ k) ∘ₗ P₂) B - ((P₁ ^ k - Q ^ k) ∘ₗ Q) B := by rw [hcomm_p, hcomm_q]
      _ = (P₁ ^ k - Q ^ k) (P₂ B) - (P₁ ^ k - Q ^ k) (Q B) := rfl
      _ = (P₁ ^ k - Q ^ k) ((P₂ - Q) B) := by rw [← map_sub]; rfl
      _ = 0 := hk_sub
  have hl := LinearMap.congr_fun
    (LinearMap.congr_fun (pow_eq_of_comm (rightSlotOp_comm_outSlotOp N) h2 l) x) y
  simp only [P₁, Q, B, rightSlotOp_pow_apply, LinearMap.sub_apply, leftSlotOp_pow_apply,
    outSlotOp_pow_apply, LieAlgebra.lieBracket_apply, map_sub] at hl
  have hNkl : (N ^ l) ((N ^ k) ⁅x, y⁆) = (N ^ k) ((N ^ l) ⁅x, y⁆) := by
    rw [← end_pow_add_apply, ← end_pow_add_apply, add_comm]
  rw [hNkl] at hl
  apply sub_eq_zero.mp
  calc ⁅(N ^ k) x, (N ^ l) y⁆ -
        ((N ^ l) ⁅(N ^ k) x, y⁆ + (N ^ k) ⁅x, (N ^ l) y⁆ - (N ^ k) ((N ^ l) ⁅x, y⁆))
      = (⁅(N ^ k) x, (N ^ l) y⁆ - (N ^ k) ⁅x, (N ^ l) y⁆) -
          ((N ^ l) ⁅(N ^ k) x, y⁆ - (N ^ k) ((N ^ l) ⁅x, y⁆)) := by abel
    _ = 0 := sub_eq_zero.mpr hl

/-- Every natural power $N^k$ ($k \in \mathbb{N}$) of a Nijenhuis operator $N$ is a Nijenhuis
operator. -/
theorem IsNijenhuisOp.pow {N : Module.End R L} (hN : IsNijenhuisOp N) (k : ℕ) :
    IsNijenhuisOp (N ^ k) := by
  rw [isNijenhuisOp_iff]
  intro x y
  rw [nijenhuis_mixed_pow hN k k x y, map_sub, map_add]

/-- Any $R$-linear combination $a \cdot N^k + b \cdot N^l$ of powers of a Nijenhuis operator
$N$ is a Nijenhuis operator. -/
theorem IsNijenhuisOp.linearCombo_pow {N : Module.End R L} (hN : IsNijenhuisOp N) (a b : R)
    (k l : ℕ) : IsNijenhuisOp (a • N ^ k + b • N ^ l) := by
  rw [isNijenhuisOp_iff]
  intro x y
  have hkk := nijenhuis_mixed_pow hN k k x y
  have hkl := nijenhuis_mixed_pow hN k l x y
  have hlk := nijenhuis_mixed_pow hN l k x y
  have hll := nijenhuis_mixed_pow hN l l x y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, add_lie, lie_add, smul_lie, lie_smul]
  rw [hkk, hkl, hlk, hll]
  simp only [smul_sub, smul_add, map_sub, map_add, map_smul, smul_smul, mul_comm a b]
  abel

end NijenhuisPowers

/-! ### 3. Hyper-RDO KD/DN Structures and KD/DN Correspondence -/

section KDDNAlgebra

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

private lemma isRelativeDiffOp_comp_pow_pair {d : L →ₗ[R] V} {N : Module.End R L}
    (h : IsDNStructure d N) (k : ℕ) :
    IsRelativeDiffOp (d ∘ₗ (N ^ k)) ∧ IsRelativeDiffOp (d ∘ₗ (N ^ (k + 1))) := by
  induction k with
  | zero =>
    refine ⟨?_, by rw [zero_add, pow_one]; exact h.2.2⟩
    simpa only [pow_zero, Module.End.one_eq_id, LinearMap.comp_id] using h.1
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [isRelativeDiffOp_iff]
    intro x y
    have hNxy : N (N ⁅x, y⁆) = N ⁅N x, y⁆ + N ⁅x, N y⁆ - ⁅N x, N y⁆ := by
      have hnt := isNijenhuisOp_iff.mp h.2.1 x y
      rw [map_sub, map_add] at hnt
      apply sub_eq_zero.mp
      calc N (N ⁅x, y⁆) - (N ⁅N x, y⁆ + N ⁅x, N y⁆ - ⁅N x, N y⁆)
          = ⁅N x, N y⁆ - (N ⁅N x, y⁆ + N ⁅x, N y⁆ - N (N ⁅x, y⁆)) := by abel
        _ = 0 := sub_eq_zero.mpr hnt
    have hpow2 : (N ^ (k + 2)) ⁅x, y⁆ = (N ^ k) (N (N ⁅x, y⁆)) := by
      rw [end_pow_add_apply, pow_two, Module.End.mul_eq_comp, LinearMap.comp_apply]
    have hstep1 :
        d ((N ^ (k + 2)) ⁅x, y⁆) =
          d ((N ^ (k + 1)) ⁅N x, y⁆) + d ((N ^ (k + 1)) ⁅x, N y⁆) - d ((N ^ k) ⁅N x, N y⁆) := by
      rw [hpow2, hNxy, map_sub, map_add, map_sub, map_add]
      simp only [end_pow_apply_map]
    have ha := isRelativeDiffOp_iff.mp ih.2 (N x) y
    have hb := isRelativeDiffOp_iff.mp ih.2 x (N y)
    have hc := isRelativeDiffOp_iff.mp ih.1 (N x) (N y)
    simp only [LinearMap.comp_apply, end_pow_apply_map] at ha hb hc
    change d ((N ^ (k + 2)) ⁅x, y⁆) = ⁅x, d ((N ^ (k + 2)) y)⁆ - ⁅y, d ((N ^ (k + 2)) x)⁆
    rw [hstep1, ha, hb, hc]
    abel

/-- For any DN-structure $(d, N)$ and any $k \in \mathbb{N}$ (in particular for all
$k \in \mathbb{Z}_+$), $d \circ N^k$ is a relative differential operator. -/
theorem IsDNStructure.isRelativeDiffOp_comp_pow {d : L →ₗ[R] V} {N : Module.End R L}
    (h : IsDNStructure d N) (k : ℕ) : IsRelativeDiffOp (d ∘ₗ (N ^ k)) :=
  (isRelativeDiffOp_comp_pow_pair h k).1

/-- For any DN-structure $(d, N)$ and any $k \in \mathbb{N}$, $(d \circ N^k, N^k)$ is again a
DN-structure. -/
theorem IsDNStructure.pow {d : L →ₗ[R] V} {N : Module.End R L} (h : IsDNStructure d N) (k : ℕ) :
    IsDNStructure (d ∘ₗ (N ^ k)) (N ^ k) := by
  refine ⟨h.isRelativeDiffOp_comp_pow k, h.2.1.pow k, ?_⟩
  have hcomp : (d ∘ₗ (N ^ k)) ∘ₗ (N ^ k) = d ∘ₗ (N ^ (k + k)) := by
    rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← pow_add]
  rw [hcomp]
  exact h.isRelativeDiffOp_comp_pow (k + k)

/-- If $(d, N)$ is a DN-structure and $d$ is invertible, then $(N \circ d^{-1}, d)$ is a
KD-structure. -/
theorem IsDNStructure.toKDStructure (d : L ≃ₗ[R] V) {N : Module.End R L}
    (h : IsDNStructure d.toLinearMap N) :
    IsKDStructure (N ∘ₗ d.symm.toLinearMap) d.toLinearMap := by
  have hcomp : d.toLinearMap ∘ₗ ((N ∘ₗ d.symm.toLinearMap) ∘ₗ d.toLinearMap) =
      d.toLinearMap ∘ₗ N := by
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  refine ⟨?_, h.1, hcomp ▸ h.2.2⟩
  rw [LieModule.isKupershmidtOOperator_iff]
  intro u v
  let T := N ∘ₗ d.symm.toLinearMap
  have hd : ∀ x y : L, d ⁅x, y⁆ = ⁅x, d y⁆ - ⁅y, d x⁆ := fun x y ↦ by
    simpa only [LinearEquiv.coe_toLinearMap] using isRelativeDiffOp_iff.mp h.1 x y
  have hdN : ∀ x y : L, d (N ⁅x, y⁆) = ⁅x, d (N y)⁆ - ⁅y, d (N x)⁆ := fun x y ↦ by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
      isRelativeDiffOp_iff.mp h.2.2 x y
  have hNij := isNijenhuisOp_iff.mp h.2.1 (d.symm u) (d.symm v)
  have hNT : ∀ w : V, N (d.symm w) = T w := fun _ ↦ rfl
  have hT_eq : ∀ z : L, N z = T (d z) := fun z ↦ by
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have h1 : N ⁅T u, d.symm v⁆ = T (⁅T u, v⁆ - ⁅d.symm v, d (T u)⁆) := by
    rw [hT_eq ⁅T u, d.symm v⁆, hd (T u) (d.symm v), d.apply_symm_apply]
  have h2 : N ⁅d.symm u, T v⁆ = T (⁅d.symm u, d (T v)⁆ - ⁅T v, u⁆) := by
    rw [hT_eq ⁅d.symm u, T v⁆, hd (d.symm u) (T v), d.apply_symm_apply]
  have h3 : N (N ⁅d.symm u, d.symm v⁆) = T (⁅d.symm u, d (T v)⁆ - ⁅d.symm v, d (T u)⁆) := by
    rw [hT_eq (N ⁅d.symm u, d.symm v⁆), hdN (d.symm u) (d.symm v), hNT v, hNT u]
  rw [← hNT u, ← hNT v, hNij, map_sub, map_add, hNT u, hNT v, h1, h2, h3, ← map_add, ← map_sub]
  change T _ = T (⁅T u, v⁆ - ⁅T v, u⁆)
  congr 1
  abel

/-- If $(T, d)$ is a KD-structure, then $(d, T \circ d)$ is a DN-structure. -/
theorem IsKDStructure.toDNStructure {T : V →ₗ[R] L} {d : L →ₗ[R] V}
    (h : IsKDStructure T d) : IsDNStructure d (T ∘ₗ d) := by
  refine ⟨h.2.1, ?_, by simpa only [LinearMap.comp_assoc] using h.2.2⟩
  rw [isNijenhuisOp_iff]
  intro x y
  let N := T ∘ₗ d
  have hT := LieModule.isKupershmidtOOperator_iff.mp h.1
  have hd : ∀ a b : L, d ⁅a, b⁆ = ⁅a, d b⁆ - ⁅b, d a⁆ := isRelativeDiffOp_iff.mp h.2.1
  have hdN : ∀ a b : L, d (N ⁅a, b⁆) = ⁅a, d (N b)⁆ - ⁅b, d (N a)⁆ := fun a b ↦ by
    simpa only [N, LinearMap.comp_apply] using isRelativeDiffOp_iff.mp h.2.2 a b
  have hLHS : ⁅N x, N y⁆ = T (⁅N x, d y⁆ - ⁅N y, d x⁆) := hT (d x) (d y)
  have h1 : N ⁅N x, y⁆ = T (⁅N x, d y⁆ - ⁅y, d (N x)⁆) := by
    change T (d ⁅N x, y⁆) = _; rw [hd (N x) y]
  have h2 : N ⁅x, N y⁆ = T (⁅x, d (N y)⁆ - ⁅N y, d x⁆) := by
    change T (d ⁅x, N y⁆) = _; rw [hd x (N y)]
  have h3 : N (N ⁅x, y⁆) = T (⁅x, d (N y)⁆ - ⁅y, d (N x)⁆) := by
    change T (d (N ⁅x, y⁆)) = _; rw [hdN x y]
  change ⁅N x, N y⁆ = N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆)
  rw [map_sub, map_add, hLHS, h1, h2, h3, ← map_add, ← map_sub]
  congr 1
  abel

/-- For an invertible linear map $d : L \simeq_R V$, $(d, N)$ is a DN-structure if and only if
$(N \circ d^{-1}, d)$ is a KD-structure. -/
theorem isDNStructure_iff_isKDStructure (d : L ≃ₗ[R] V) (N : Module.End R L) :
    IsDNStructure d.toLinearMap N ↔ IsKDStructure (N ∘ₗ d.symm.toLinearMap) d.toLinearMap := by
  refine ⟨fun h ↦ h.toKDStructure d, fun h ↦ ?_⟩
  have heq : (N ∘ₗ d.symm.toLinearMap) ∘ₗ d.toLinearMap = N := by
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  simpa only [heq] using h.toDNStructure

end KDDNAlgebra

section HyperKDDN

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- Every $\varepsilon$-hyper relative differential operator induces KD-structures $(T_i, d_k)$ for
all $i \neq k \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isKDStructure_of_ne {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}
    (h : IsHyperRDO ε d) {i k : ZMod 3} (hik : i ≠ k) :
    IsKDStructure (d i).symm.toLinearMap (d k).toLinearMap := by
  refine ⟨h.isKupershmidtOOperator i, h.isRelativeDiffOp k, ?_⟩
  rw [← LinearMap.comp_assoc, LinearMap.comp_assoc (d k).toLinearMap, h.inv_comp_eq i k]
  rcases zmod3_ne_cases_dn hik.symm with rfl | rfl
  · have hne : k + 1 ≠ k := zmod3_add_one_ne_self_dn k
    simp only [hne, ↓reduceIte]
    have hc := (h.comp_nijOp_sub_one k).1.trans (h.comp_nijOp_sub_one k).2
    rw [hc]
    exact (h.isRelativeDiffOp (k + 1)).smul (ε (k - 1))
  · have hne1 : k - 1 ≠ k := zmod3_sub_one_ne_self_dn k
    have hne2 : k - 1 ≠ k + 1 := zmod3_sub_one_ne_add_one_dn k
    simp only [hne1, hne2, ↓reduceIte, LinearMap.comp_smul]
    have hc := (comp_nijOp_add_one d k).1.trans (comp_nijOp_add_one d k).2
    rw [hc]
    exact (h.isRelativeDiffOp (k - 1)).smul (ε (k + 1))

/-- Every $\varepsilon$-hyper relative differential operator induces DN-structures $(d_i, N_k)$ for
all $i \neq k \in \mathbb{Z}_3$. -/
theorem IsHyperRDO.isDNStructure_of_ne {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}
    (h : IsHyperRDO ε d) {i k : ZMod 3} (hik : i ≠ k) :
    IsDNStructure (d i).toLinearMap (nijOp d k) := by
  refine ⟨h.isRelativeDiffOp i, h.isNijenhuisOp_nijOp k, ?_⟩
  rw [(h.comp_nijOp_of_ne hik).2]
  split_ifs
  · exact h.isRelativeDiffOp (i - 1)
  · exact (h.isRelativeDiffOp (i + 1)).smul (ε (i - 1))

end HyperKDDN

/-! ### 4. Dual-Nijenhuis Pairs and Deformed Representations -/

section DualNijenhuisPred

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- A pair $(N, S)$ of linear endomorphisms $N \in \mathfrak{gl}(L)$ and $S \in \mathfrak{gl}(V)$
is a *dual-Nijenhuis pair* if $N$ is a Nijenhuis operator on $L$ and
$\rho(Nx)(Sv) = S(\rho(Nx)v) + \rho(x)(S^2 v) - S(\rho(x)(Sv))$ for all $x \in L$, $v \in V$. -/
def IsDualNijenhuisPair (N : Module.End R L) (S : Module.End R V) : Prop :=
  IsNijenhuisOp N ∧
    ∀ (x : L) (v : V), ⁅N x, S v⁆ = S ⁅N x, v⁆ + ⁅x, S (S v)⁆ - S ⁅x, S v⁆

/-- Definitional unfolding of `IsDualNijenhuisPair`. -/
theorem isDualNijenhuisPair_def (N : Module.End R L) (S : Module.End R V) :
    IsDualNijenhuisPair N S =
      (IsNijenhuisOp N ∧
        ∀ (x : L) (v : V), ⁅N x, S v⁆ = S ⁅N x, v⁆ + ⁅x, S (S v)⁆ - S ⁅x, S v⁆) := rfl

/-- Pointwise characterization of `IsDualNijenhuisPair`. -/
@[simp, grind =]
theorem isDualNijenhuisPair_iff {N : Module.End R L} {S : Module.End R V} :
    IsDualNijenhuisPair N S ↔
      IsNijenhuisOp N ∧
        ∀ (x : L) (v : V), ⁅N x, S v⁆ = S ⁅N x, v⁆ + ⁅x, S (S v)⁆ - S ⁅x, S v⁆ := Iff.rfl

/-- Projection to the Nijenhuis operator hypothesis of a dual-Nijenhuis pair. -/
theorem IsDualNijenhuisPair.isNijenhuisOp {N : Module.End R L} {S : Module.End R V}
    (h : IsDualNijenhuisPair N S) : IsNijenhuisOp N := h.1

/-- Negating both $N$ and $S$ preserves dual-Nijenhuis pairs. -/
theorem IsDualNijenhuisPair.neg {N : Module.End R L} {S : Module.End R V}
    (h : IsDualNijenhuisPair N S) : IsDualNijenhuisPair (-N) (-S) := by
  refine ⟨h.1.neg, fun x v ↦ ?_⟩
  simpa only [LinearMap.neg_apply, neg_lie, lie_neg, neg_neg, map_neg] using h.2 x v

end DualNijenhuisPred

section DualNijenhuisOps

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- The deformed action $\varrho(x)(v) = \rho(Nx)v - [\rho(x), S](v) =
\rho(Nx)v + S(\rho(x)v) - \rho(x)(Sv)$ on $V$ associated to endomorphisms $(N, S)$. -/
def dualNijAction (N : Module.End R L) (S : Module.End R V) : L →ₗ[R] Module.End R V where
  toFun x :=
    { toFun := fun v ↦ ⁅N x, v⁆ + S ⁅x, v⁆ - ⁅x, S v⁆
      map_add' := fun u v ↦ by simp only [lie_add, map_add]; abel
      map_smul' := fun r v ↦ by simp only [lie_smul, map_smul, smul_add, smul_sub]; rfl }
  map_add' x y := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_lie]
    abel
  map_smul' r x := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_lie,
      smul_add, smul_sub]
    rfl

/-- Definitional unfolding of `dualNijAction`. -/
theorem dualNijAction_def (N : Module.End R L) (S : Module.End R V) (x : L) (v : V) :
    dualNijAction N S x v = ⁅N x, v⁆ + S ⁅x, v⁆ - ⁅x, S v⁆ := rfl

/-- Pointwise evaluation of `dualNijAction`. -/
@[simp, grind =]
theorem dualNijAction_apply (N : Module.End R L) (S : Module.End R V) (x : L) (v : V) :
    dualNijAction N S x v = ⁅N x, v⁆ + S ⁅x, v⁆ - ⁅x, S v⁆ := rfl

private lemma toEnd_comm_pow_right {N : Module.End R L} {S : Module.End R V}
    (h : IsDualNijenhuisPair N S) (j : ℕ) (x : L) :
    LieModule.toEnd R L V (N x) * (S ^ j) - (S ^ j) * LieModule.toEnd R L V (N x) =
      (LieModule.toEnd R L V x * (S ^ j) - (S ^ j) * LieModule.toEnd R L V x) * S := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hbase : LieModule.toEnd R L V (N x) * S - S * LieModule.toEnd R L V (N x) =
        (LieModule.toEnd R L V x * S - S * LieModule.toEnd R L V x) * S := by
      ext v
      simp only [LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
        LieModule.toEnd_apply_apply]
      apply sub_eq_zero.mp
      have h2 := h.2 x v
      calc ⁅N x, S v⁆ - S ⁅N x, v⁆ - (⁅x, S (S v)⁆ - S ⁅x, S v⁆)
          = ⁅N x, S v⁆ - (S ⁅N x, v⁆ + ⁅x, S (S v)⁆ - S ⁅x, S v⁆) := by abel
        _ = 0 := sub_eq_zero.mpr h2
    let A := LieModule.toEnd R L V (N x)
    let B := LieModule.toEnd R L V x
    have hpow : ∀ C : Module.End R V, C * (S ^ (j + 1)) - (S ^ (j + 1)) * C =
        (C * S - S * C) * (S ^ j) + S * (C * (S ^ j) - (S ^ j) * C) := fun C ↦ by
      rw [pow_succ']
      noncomm_ring
    change A * (S ^ (j + 1)) - (S ^ (j + 1)) * A = (B * (S ^ (j + 1)) - (S ^ (j + 1)) * B) * S
    rw [hpow A, hpow B, hbase, ih]
    have hcommS : S * (S ^ j) = (S ^ j) * S := by rw [← pow_succ', ← pow_succ]
    calc (B * S - S * B) * S * (S ^ j) + S * ((B * (S ^ j) - (S ^ j) * B) * S)
        = (B * S - S * B) * (S * (S ^ j)) + S * (B * (S ^ j) - (S ^ j) * B) * S := by
          noncomm_ring
      _ = (B * S - S * B) * ((S ^ j) * S) + S * (B * (S ^ j) - (S ^ j) * B) * S := by
          rw [hcommS]
      _ = ((B * S - S * B) * (S ^ j) + S * (B * (S ^ j) - (S ^ j) * B)) * S := by
          noncomm_ring

private lemma toEnd_pow_comm_pow {N : Module.End R L} {S : Module.End R V}
    (h : IsDualNijenhuisPair N S) (k j : ℕ) (x : L) :
    LieModule.toEnd R L V ((N ^ k) x) * (S ^ j) - (S ^ j) * LieModule.toEnd R L V ((N ^ k) x) =
      (LieModule.toEnd R L V x * (S ^ j) - (S ^ j) * LieModule.toEnd R L V x) * (S ^ k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [end_pow_succ_apply, toEnd_comm_pow_right h j ((N ^ k) x), ih x, mul_assoc, ← pow_succ]

/-- Iterated dual-Nijenhuis identity relating $(N^k, S^j)$ and $(x, S^k v)$. -/
theorem toEnd_pow_comm_pow_apply {N : Module.End R L} {S : Module.End R V}
    (h : IsDualNijenhuisPair N S) (k j : ℕ) (x : L) (v : V) :
    ⁅(N ^ k) x, (S ^ j) v⁆ =
      (S ^ j) ⁅(N ^ k) x, v⁆ + ⁅x, (S ^ j) ((S ^ k) v)⁆ - (S ^ j) ⁅x, (S ^ k) v⁆ := by
  have hco := LinearMap.congr_fun (toEnd_pow_comm_pow h k j x) v
  simp only [LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
    LieModule.toEnd_apply_apply] at hco
  apply sub_eq_zero.mp
  calc ⁅(N ^ k) x, (S ^ j) v⁆ -
        ((S ^ j) ⁅(N ^ k) x, v⁆ + ⁅x, (S ^ j) ((S ^ k) v)⁆ - (S ^ j) ⁅x, (S ^ k) v⁆)
      = (⁅(N ^ k) x, (S ^ j) v⁆ - (S ^ j) ⁅(N ^ k) x, v⁆) -
          (⁅x, (S ^ j) ((S ^ k) v)⁆ - (S ^ j) ⁅x, (S ^ k) v⁆) := by abel
    _ = 0 := sub_eq_zero.mpr hco

/-- For a dual-Nijenhuis pair $(N, S)$, any $R$-linear combination $(a \cdot N^k + b \cdot N^l,
a \cdot S^k + b \cdot S^l)$ of powers is again a dual-Nijenhuis pair. -/
theorem IsDualNijenhuisPair.pow_linearCombo {N : Module.End R L} {S : Module.End R V}
    (h : IsDualNijenhuisPair N S) (a b : R) (k l : ℕ) :
    IsDualNijenhuisPair (a • N ^ k + b • N ^ l) (a • S ^ k + b • S ^ l) := by
  refine ⟨h.1.linearCombo_pow a b k l, fun x v ↦ ?_⟩
  have hkk := toEnd_pow_comm_pow_apply h k k x v
  have hkl := toEnd_pow_comm_pow_apply h k l x v
  have hlk := toEnd_pow_comm_pow_apply h l k x v
  have hll := toEnd_pow_comm_pow_apply h l l x v
  have hcommS : (S ^ l) ((S ^ k) v) = (S ^ k) ((S ^ l) v) := by
    rw [← end_pow_add_apply, ← end_pow_add_apply, add_comm]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, add_lie, lie_add, smul_lie, lie_smul,
    map_add, map_smul]
  rw [hkk, hkl, hlk, hll, hcommS]
  simp only [smul_add, smul_sub, smul_smul, mul_comm a b]
  abel

/-- Simultaneous scalar multiplication $(c \cdot N, c \cdot S)$ preserves dual-Nijenhuis pairs. -/
theorem IsDualNijenhuisPair.smul (c : R) {N : Module.End R L} {S : Module.End R V}
    (h : IsDualNijenhuisPair N S) : IsDualNijenhuisPair (c • N) (c • S) := by
  simpa only [pow_one, zero_smul, add_zero] using h.pow_linearCombo c 0 1 0

end DualNijenhuisOps

/-- Wrapper equipping an $L$-module $V$ with the deformed representation
$\varrho(x) = \rho(Nx) - [\rho(x), S]$ of the deformed Lie algebra
$(L, [\cdot, \cdot]_N)$. -/
@[ext]
structure DualNijModule {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] (N : Module.End R L) (S : Module.End R V) where
  /-- Underlying vector in $V$. -/
  toMod : V

namespace DualNijModule

section Basic

variable {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup V] [Module R V] {N : Module.End R L} {S : Module.End R V}

instance : Zero (DualNijModule N S) := ⟨⟨0⟩⟩
instance : Inhabited (DualNijModule N S) := ⟨0⟩
instance : Add (DualNijModule N S) := ⟨fun u v ↦ ⟨u.toMod + v.toMod⟩⟩
instance : Neg (DualNijModule N S) := ⟨fun u ↦ ⟨-u.toMod⟩⟩
instance : Sub (DualNijModule N S) := ⟨fun u v ↦ ⟨u.toMod - v.toMod⟩⟩
instance : SMul ℕ (DualNijModule N S) := ⟨fun n u ↦ ⟨n • u.toMod⟩⟩
instance : SMul ℤ (DualNijModule N S) := ⟨fun z u ↦ ⟨z • u.toMod⟩⟩
instance : SMul R (DualNijModule N S) := ⟨fun r u ↦ ⟨r • u.toMod⟩⟩

/-- Underlying element of zero in `DualNijModule`. -/
@[simp, grind =] theorem toMod_zero : (0 : DualNijModule N S).toMod = 0 := rfl

/-- Underlying element of a sum in `DualNijModule`. -/
@[simp, grind =] theorem toMod_add (u v : DualNijModule N S) :
    (u + v).toMod = u.toMod + v.toMod := rfl

/-- Underlying element of a negation in `DualNijModule`. -/
@[simp, grind =] theorem toMod_neg (u : DualNijModule N S) : (-u).toMod = -u.toMod := rfl

/-- Underlying element of a difference in `DualNijModule`. -/
@[simp, grind =] theorem toMod_sub (u v : DualNijModule N S) :
    (u - v).toMod = u.toMod - v.toMod := rfl

/-- Underlying element of scalar multiplication in `DualNijModule`. -/
@[simp, grind =] theorem toMod_smul (r : R) (u : DualNijModule N S) :
    (r • u).toMod = r • u.toMod := rfl

instance : AddCommGroup (DualNijModule N S) :=
  Function.Injective.addCommGroup DualNijModule.toMod (fun _ _ h ↦ DualNijModule.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module R (DualNijModule N S) :=
  Function.Injective.module R
    { toFun := DualNijModule.toMod, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ DualNijModule.ext h) (fun _ _ ↦ rfl)

variable (R N S) in
/-- Canonical $R$-linear equivalence `DualNijModule N S ≃ₗ[R] V`. -/
def equiv : DualNijModule N S ≃ₗ[R] V where
  toFun u := u.toMod
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `DualNijModule.equiv`. -/
@[simp, grind =]
theorem equiv_apply (u : DualNijModule N S) : equiv R N S u = u.toMod := rfl

/-- Pointwise evaluation of `(DualNijModule.equiv R N S).symm`. -/
@[simp, grind =]
theorem equiv_symm_apply (v : V) : (equiv R N S).symm v = ⟨v⟩ := rfl

end Basic

section LieAction

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

instance {N : Module.End R L} {S : Module.End R V} :
    Bracket (LinearMap.BilinLie (deformedBracket N)) (DualNijModule N S) where
  bracket x u := ⟨dualNijAction N S x.val u.toMod⟩

/-- Pointwise evaluation of the deformed Lie bracket on `DualNijModule`. -/
@[simp, grind =]
theorem lie_toMod {N : Module.End R L} {S : Module.End R V}
    (x : LinearMap.BilinLie (deformedBracket N)) (u : DualNijModule N S) :
    ⁅x, u⁆.toMod = dualNijAction N S x.val u.toMod := rfl

private lemma dualNijAction_leibniz {N : Module.End R L} {S : Module.End R V}
    (h : IsDualNijenhuisPair N S) (x y : L) (v : V) :
    dualNijAction N S (deformedBracket N x y) v =
      dualNijAction N S x (dualNijAction N S y v) -
        dualNijAction N S y (dualNijAction N S x v) := by
  let ρ := LieModule.toEnd R L V
  have hdef : ∀ z : L, dualNijAction N S z = ρ (N z) - (ρ z * S - S * ρ z) := fun z ↦ by
    ext w
    simp only [dualNijAction_apply, LinearMap.sub_apply, Module.End.mul_eq_comp,
      LinearMap.comp_apply, ρ, LieModule.toEnd_apply_apply]
    abel
  have hco : ∀ z : L, ρ (N z) * S - S * ρ (N z) = (ρ z * S - S * ρ z) * S := fun z ↦ by
    simpa only [pow_one] using toEnd_comm_pow_right h 1 z
  have hNxy : N (deformedBracket N x y) = ⁅N x, N y⁆ := h.1.map_deformedBracket x y
  have hρbr : ∀ a b : L, ρ ⁅a, b⁆ = ρ a * ρ b - ρ b * ρ a := fun a b ↦ by
    ext w
    simp only [ρ, LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_eq_comp, LinearMap.comp_apply, LieModule.toEnd_apply_apply]
  have hρdef : ρ (deformedBracket N x y) =
      (ρ (N x) * ρ y - ρ y * ρ (N x)) + (ρ x * ρ (N y) - ρ (N y) * ρ x) - ρ (N ⁅x, y⁆) := by
    rw [deformedBracket_apply, map_sub, map_add, hρbr (N x) y, hρbr x (N y)]
  have step : dualNijAction N S (deformedBracket N x y) =
      dualNijAction N S x * dualNijAction N S y - dualNijAction N S y * dualNijAction N S x := by
    rw [hdef (deformedBracket N x y), hNxy, hρbr (N x) (N y), hdef x, hdef y]
    have hcomm_def : ρ (deformedBracket N x y) * S - S * ρ (deformedBracket N x y) =
        ((ρ (N x) * ρ y - ρ y * ρ (N x)) * S - S * (ρ (N x) * ρ y - ρ y * ρ (N x))) +
          ((ρ x * ρ (N y) - ρ (N y) * ρ x) * S - S * (ρ x * ρ (N y) - ρ (N y) * ρ x)) -
          (ρ (N ⁅x, y⁆) * S - S * ρ (N ⁅x, y⁆)) := by
      rw [hρdef]; noncomm_ring
    have hcx := hco x
    have hcy := hco y
    have hcxy := hco ⁅x, y⁆
    rw [hρbr x y] at hcxy
    rw [hcomm_def, hcxy]
    have h1 : (ρ (N x) * ρ y - ρ y * ρ (N x)) * S - S * (ρ (N x) * ρ y - ρ y * ρ (N x)) =
        (ρ (N x) * S - S * ρ (N x)) * ρ y - ρ y * (ρ (N x) * S - S * ρ (N x)) +
          (ρ (N x) * (ρ y * S - S * ρ y) - (ρ y * S - S * ρ y) * ρ (N x)) := by noncomm_ring
    have h2 : (ρ x * ρ (N y) - ρ (N y) * ρ x) * S - S * (ρ x * ρ (N y) - ρ (N y) * ρ x) =
        (ρ x * S - S * ρ x) * ρ (N y) - ρ (N y) * (ρ x * S - S * ρ x) +
          (ρ x * (ρ (N y) * S - S * ρ (N y)) - (ρ (N y) * S - S * ρ (N y)) * ρ x) := by
      noncomm_ring
    rw [h1, h2, hcx, hcy]
    noncomm_ring
  simpa only [LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply] using
    LinearMap.congr_fun step v

end LieAction

end DualNijModule

section DualNijInstances

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- For a dual-Nijenhuis pair $(N, S)$, `DualNijModule N S` is a `LieRingModule` over
`LinearMap.BilinLie (deformedBracket N)`. -/
@[instance_reducible]
def IsDualNijenhuisPair.dualNijLieRingModule {N : Module.End R L} {S : Module.End R V}
    (h : IsDualNijenhuisPair N S) :
    @LieRingModule (LinearMap.BilinLie (deformedBracket N)) (DualNijModule N S)
      h.isNijenhuisOp.deformedLieRing _ :=
  @LieRingModule.mk (LinearMap.BilinLie (deformedBracket N)) (DualNijModule N S)
    h.isNijenhuisOp.deformedLieRing _ inferInstance
    (fun x y u ↦ by
      ext
      change dualNijAction N S (x.val + y.val) u.toMod =
        dualNijAction N S x.val u.toMod + dualNijAction N S y.val u.toMod
      rw [map_add, LinearMap.add_apply])
    (fun x u v ↦ by
      ext
      change dualNijAction N S x.val (u.toMod + v.toMod) =
        dualNijAction N S x.val u.toMod + dualNijAction N S x.val v.toMod
      rw [map_add])
    (fun x y u ↦ by
      ext
      have hleb := DualNijModule.dualNijAction_leibniz h x.val y.val u.toMod
      change dualNijAction N S x.val (dualNijAction N S y.val u.toMod) =
        dualNijAction N S (deformedBracket N x.val y.val) u.toMod +
          dualNijAction N S y.val (dualNijAction N S x.val u.toMod)
      rw [hleb]
      abel)

/-- For a dual-Nijenhuis pair $(N, S)$, `DualNijModule N S` is a `LieModule R` over
`LinearMap.BilinLie (deformedBracket N)`. -/
theorem IsDualNijenhuisPair.dualNijLieModule {N : Module.End R L} {S : Module.End R V}
    (h : IsDualNijenhuisPair N S) :
    @LieModule R (LinearMap.BilinLie (deformedBracket N)) (DualNijModule N S) _
      h.isNijenhuisOp.deformedLieRing h.isNijenhuisOp.deformedLieAlgebra _ _
      h.dualNijLieRingModule :=
  @LieModule.mk R (LinearMap.BilinLie (deformedBracket N)) (DualNijModule N S) _
    h.isNijenhuisOp.deformedLieRing h.isNijenhuisOp.deformedLieAlgebra _ _
    h.dualNijLieRingModule
    (fun r x u ↦ by
      ext
      change dualNijAction N S (r • x.val) u.toMod = r • dualNijAction N S x.val u.toMod
      rw [map_smul, LinearMap.smul_apply])
    (fun r x u ↦ by
      ext
      change dualNijAction N S x.val (r • u.toMod) = r • dualNijAction N S x.val u.toMod
      rw [map_smul])

/-- Fact-keyed `LieRingModule` instance on `DualNijModule N S`. -/
instance instLieRingModuleDualNijModule (N : Module.End R L) (S : Module.End R V)
    [hN : Fact (IsNijenhuisOp N)] [hNS : Fact (IsDualNijenhuisPair N S)] :
    LieRingModule (LinearMap.BilinLie (deformedBracket N)) (DualNijModule N S) where
  add_lie x y u := by
    ext
    simp only [DualNijModule.lie_toMod, LinearMap.BilinLie.add_val, DualNijModule.toMod_add,
      map_add, LinearMap.add_apply]
  lie_add x u v := by
    ext
    simp only [DualNijModule.lie_toMod, DualNijModule.toMod_add, map_add]
  leibniz_lie x y u := by
    ext
    simp only [DualNijModule.lie_toMod, LinearMap.BilinLie.lie_val, DualNijModule.toMod_add]
    have hleb := DualNijModule.dualNijAction_leibniz hNS.out x.val y.val u.toMod
    change dualNijAction N S x.val (dualNijAction N S y.val u.toMod) =
      dualNijAction N S (deformedBracket N x.val y.val) u.toMod +
        dualNijAction N S y.val (dualNijAction N S x.val u.toMod)
    rw [hleb]
    abel

/-- Fact-keyed `LieModule` instance on `DualNijModule N S`. -/
instance instLieModuleDualNijModule (N : Module.End R L) (S : Module.End R V)
    [hN : Fact (IsNijenhuisOp N)] [hNS : Fact (IsDualNijenhuisPair N S)] :
    LieModule R (LinearMap.BilinLie (deformedBracket N)) (DualNijModule N S) where
  smul_lie r x u := by
    ext
    simp only [DualNijModule.lie_toMod, LinearMap.BilinLie.smul_val, DualNijModule.toMod_smul,
      map_smul, LinearMap.smul_apply]
  lie_smul r x u := by
    ext
    simp only [DualNijModule.lie_toMod, DualNijModule.toMod_smul, map_smul]

end DualNijInstances

end Papers.arxiv_2604_18927
