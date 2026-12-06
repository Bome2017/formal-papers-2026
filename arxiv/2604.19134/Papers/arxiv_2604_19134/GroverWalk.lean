module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Kiyoto Yoshino, "Arc search in
   graphs via Szegedy walks", arXiv:2604.19134 (v1), https://arxiv.org/abs/2604.19134v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GroverWalk
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Grover Walk Matrices and Automorphism Intertwining Relations

Formalizes Section 2 ("Preliminaries") of Sho Kubota and Kiyoto Yoshino,
*Arc search in graphs via Szegedy walks* (`arXiv:2604.19134v1`,
`main_02.tex`), defining the Grover boundary matrix $d$, shift
matrix $S$, Grover time-evolution matrix $U = S(2d^*d - I)$, vertex and arc permutation matrices
$M_g$ and $N_{\tilde{g}}$, and proving Lemma 2.1 ($d N_{\tilde{g}} = M_g d$ and
$S N_{\tilde{g}} = N_{\tilde{g}} S$).

## Main declarations

- **Dart degree & fiber helpers**: `dartSndEquivNeighborSet`, `dartFstEquivNeighborSet`,
  `degree_fst_pos`, `degree_snd_pos`, `card_dart_filter_snd_eq_degree`,
  `card_dart_filter_fst_eq_degree`.
- **Grover walk matrices**: `groverBoundary` ($d$),
  `groverBoundary_eq_map_dartIncidence_mul_dartReversal`, `groverBoundary_mul_conjTranspose`
  ($dd^* = I$), `groverBoundary_mul_conjTranspose_mul_self` ($dd^*d = d$), `groverShift` ($S$),
  `groverShift_mul_self` ($S^2 = I$), `groverWalk` ($U = S(2d^*d - I)$),
  `groverWalk_eq_groverMatrix` ($U = U(G)$).
- **Automorphism permutation matrices**: `iso_degree_apply`, `vertexPermMatrix` ($M_g$),
  `instMulActionAutDart`, `arcPermMatrix` ($N_{\tilde{g}}$).
- **Lemma 2.1 (`main_02.tex:280–288`, Eq. (2.2), Eq. (2.3))**:
  `groverBoundary_mul_arcPermMatrix`, `groverBoundary_conjTranspose_mul_vertexPermMatrix`,
  `groverShift_mul_arcPermMatrix`, `groverBoundary_and_groverShift_mul_arcPermMatrix`.

## Source correspondence

- Section 2 (`main_02.tex:187–289`): Eq. (2.1) (`main_02.tex:251`) and Lemma 2.1 (Eq. (2.2) and
  Eq. (2.3), `main_02.tex:280–288`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19134

open Finset Matrix SimpleGraph

/-! ### 1. Dart Degree and Fiber Helpers -/

section DartFibers

variable {V : Type*} (G : SimpleGraph V)

/-- Equivalence between darts of `G` with terminus `x` (`a.snd = x`) and the neighbor set
`G.neighborSet x` via `a ↦ a.fst`. -/
@[nolint defsWithUnderscore]
def dartSndEquivNeighborSet (x : V) : {a : G.Dart // a.snd = x} ≃ G.neighborSet x where
  toFun := fun ⟨a, ha⟩ ↦ ⟨a.fst, by rw [← ha]; exact a.adj.symm⟩
  invFun y := ⟨⟨(y.1, x), y.2.symm⟩, rfl⟩
  left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (Dart.ext _ _ (Prod.ext rfl ha.symm))
  right_inv _ := rfl

/-- Equivalence between darts of `G` with origin `x` (`a.fst = x`) and the neighbor set
`G.neighborSet x` via `a ↦ a.snd`. -/
@[nolint defsWithUnderscore]
def dartFstEquivNeighborSet (x : V) : {a : G.Dart // a.fst = x} ≃ G.neighborSet x where
  toFun := fun ⟨a, ha⟩ ↦ ⟨a.snd, by rw [← ha]; exact a.adj⟩
  invFun y := ⟨⟨(x, y.1), y.2⟩, rfl⟩
  left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (Dart.ext _ _ (Prod.ext ha.symm rfl))
  right_inv _ := rfl

/-- The terminus of the reversed dart `d.symm` equals the origin `d.fst`. -/
@[scoped simp]
theorem dart_snd_symm {G : SimpleGraph V} (d : G.Dart) : d.symm.snd = d.fst := rfl

end DartFibers

section DartDegree

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The origin `a.fst` of any dart `a : G.Dart` has positive degree in `G`. -/
theorem degree_fst_pos (a : G.Dart) : 0 < G.degree a.fst := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨a.snd, (G.mem_neighborFinset a.fst a.snd).mpr a.adj⟩

/-- The terminus `a.snd` of any dart `a : G.Dart` has positive degree in `G`. -/
theorem degree_snd_pos (a : G.Dart) : 0 < G.degree a.snd :=
  degree_fst_pos a.symm

variable [DecidableEq V] (G)

/-- The number of darts of `G` with terminus `x` (`a.snd = x`) equals `G.degree x`. -/
theorem card_dart_filter_snd_eq_degree (x : V) :
    (Finset.univ.filter fun a : G.Dart ↦ a.snd = x).card = G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun a _ ↦ a.fst) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
    (fun y hy ↦ ⟨⟨(y, x), ((G.mem_neighborFinset x y).mp hy).symm⟩, by simp, rfl⟩)
  · rw [Finset.mem_filter] at ha; rw [G.mem_neighborFinset, ← ha.2]; exact a.adj.symm
  · rw [Finset.mem_filter] at ha₁ ha₂; exact Dart.ext _ _ (Prod.ext h (ha₁.2.trans ha₂.2.symm))

/-- The number of darts of `G` with origin `x` (`a.fst = x`) equals `G.degree x`. -/
theorem card_dart_filter_fst_eq_degree (x : V) :
    (Finset.univ.filter fun a : G.Dart ↦ a.fst = x).card = G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun a _ ↦ a.snd) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
    (fun y hy ↦ ⟨⟨(x, y), (G.mem_neighborFinset x y).mp hy⟩, by simp, rfl⟩)
  · rw [Finset.mem_filter] at ha; rw [G.mem_neighborFinset, ← ha.2]; exact a.adj
  · rw [Finset.mem_filter] at ha₁ ha₂; exact Dart.ext _ _ (Prod.ext (ha₁.2.trans ha₂.2.symm) h)

end DartDegree

/-! ### 2. Section 2 — Grover Walk Matrices -/

section GroverBoundary

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Grover boundary matrix `d ∈ ℂ^{V × G.Dart}` with entry
`d_{x, a} = (1 / √(deg x)) δ_{x, a.snd}`. -/
@[nolint defsWithUnderscore]
noncomputable def groverBoundary : Matrix V G.Dart ℂ :=
  Matrix.of fun x a ↦ if x = a.snd then (1 : ℂ) / ((Real.sqrt (G.degree x) : ℝ) : ℂ) else 0

/-- Definitional expansion of `groverBoundary`. -/
theorem groverBoundary_def :
    groverBoundary G =
      Matrix.of fun x a ↦ if x = a.snd then (1 : ℂ) / ((Real.sqrt (G.degree x) : ℝ) : ℂ) else 0 :=
  by rfl

@[simp, grind =]
theorem groverBoundary_apply (x : V) (a : G.Dart) :
    groverBoundary G x a =
      if x = a.snd then (1 : ℂ) / ((Real.sqrt (G.degree x) : ℝ) : ℂ) else 0 := by rfl

/-- Entry of the conjugate transpose `d^*` of the Grover boundary matrix. -/
@[grind =]
theorem groverBoundary_conjTranspose_apply (a : G.Dart) (x : V) :
    (groverBoundary G)ᴴ a x =
      if x = a.snd then (1 : ℂ) / ((Real.sqrt (G.degree x) : ℝ) : ℂ) else 0 := by
  rw [Matrix.conjTranspose_apply, groverBoundary_apply]; split_ifs <;> simp

/-- Entrywise product `(d d^*)_{x, y} = 1` if `x = y` and `0 < G.degree x`, and `0` otherwise. -/
theorem groverBoundary_mul_conjTranspose_apply (x y : V) :
    (groverBoundary G * (groverBoundary G)ᴴ) x y =
      if x = y ∧ 0 < G.degree x then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hxy : x = y
  · subst hxy
    have hsum : (∑ a : G.Dart, groverBoundary G x a * (groverBoundary G)ᴴ a x) =
        ∑ a ∈ Finset.univ.filter (fun a : G.Dart ↦ a.snd = x),
          ((1 : ℂ) / ((Real.sqrt (G.degree x) : ℝ) : ℂ)) *
            ((1 : ℂ) / ((Real.sqrt (G.degree x) : ℝ) : ℂ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [groverBoundary_apply, groverBoundary_conjTranspose_apply]
      by_cases ha : a.snd = x
      · rw [ha]; simp
      · have ha' : x ≠ a.snd := Ne.symm ha; simp [ha, ha']
    rw [hsum, Finset.sum_const, card_dart_filter_snd_eq_degree G x, nsmul_eq_mul]
    by_cases hdeg : 0 < G.degree x
    · have hdeg_ne : (G.degree x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
      have hsq : ((Real.sqrt (G.degree x) : ℝ) : ℂ) * ((Real.sqrt (G.degree x) : ℝ) : ℂ) =
          (G.degree x : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (G.degree x))
      simp only [true_and, hdeg, ↓reduceIte, div_mul_div_comm, one_mul, hsq]
      exact mul_div_cancel₀ 1 hdeg_ne
    · simp [Nat.eq_zero_of_not_pos hdeg]
  · simp only [hxy, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : x = a.snd
    · have hy : y ≠ a.snd := fun h ↦ hxy (ha.trans h.symm)
      simp [ha, hy]
    · simp [ha]

/-- On a graph without isolated vertices, `d d^* = I`. -/
theorem groverBoundary_mul_conjTranspose (hdeg : ∀ x : V, 0 < G.degree x) :
    groverBoundary G * (groverBoundary G)ᴴ = 1 := by
  ext x y; rw [groverBoundary_mul_conjTranspose_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp [hdeg x]
  · simp [hxy]

/-- Unconditional partial-isometry identity `d d^* d = d`. -/
theorem groverBoundary_mul_conjTranspose_mul_self :
    groverBoundary G * (groverBoundary G)ᴴ * groverBoundary G = groverBoundary G := by
  ext x a; rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single x (fun y _ hy ↦ by
    rw [groverBoundary_mul_conjTranspose_apply]; simp [Ne.symm hy])
    (fun h ↦ absurd (Finset.mem_univ x) h)]
  rw [groverBoundary_mul_conjTranspose_apply, groverBoundary_apply]
  by_cases ha : x = a.snd
  · simp [ha, ha ▸ degree_snd_pos a]
  · simp [ha]

/-- Compatibility bridge identifying `groverBoundary G` with the complexification of
`G.dartIncidenceᵀ * G.dartReversal` from `PaperLib`. -/
theorem groverBoundary_eq_map_dartIncidence_mul_dartReversal :
    groverBoundary G = (G.dartIncidenceᵀ * G.dartReversal).map Complex.ofRealHom := by
  ext x a
  rw [groverBoundary_apply, Matrix.map_apply, Matrix.mul_apply,
    Finset.sum_eq_single a.symm (fun b _ hb ↦ by simp [hb])
      (fun h ↦ absurd (Finset.mem_univ a.symm) h)]
  simp only [Matrix.transpose_apply, G.dartIncidence_apply, G.dartReversal_apply, ↓reduceIte,
    mul_one, Dart.fst_symm]
  by_cases ha : a.snd = x
  · simp [ha, one_div]
  · simp [ha, Ne.symm ha]

end GroverBoundary

section GroverShiftDef

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- The arc-reversal Grover shift matrix `S ∈ ℂ^{G.Dart × G.Dart}` with entry
`S_{a, b} = δ_{a, b.symm}`, obtained by complexifying `SimpleGraph.dartReversal`. -/
@[nolint defsWithUnderscore]
def groverShift : Matrix G.Dart G.Dart ℂ :=
  G.dartReversal.map Complex.ofRealHom

/-- Definitional expansion of `groverShift`. -/
theorem groverShift_def :
    groverShift G = G.dartReversal.map Complex.ofRealHom := by rfl

@[simp, grind =]
theorem groverShift_apply (a b : G.Dart) :
    groverShift G a b = if a = b.symm then 1 else 0 := by
  rw [groverShift_def, Matrix.map_apply, SimpleGraph.dartReversal_apply]
  split_ifs <;> simp

@[simp]
theorem groverShift_transpose : (groverShift G)ᵀ = groverShift G := by
  ext a b
  have hiff : b = a.symm ↔ a = b.symm := ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
  simp [Matrix.transpose_apply, hiff]

@[simp]
theorem groverShift_conjTranspose : (groverShift G)ᴴ = groverShift G := by
  ext a b
  have hiff : b = a.symm ↔ a = b.symm := ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
  simp [Matrix.conjTranspose_apply, hiff]

end GroverShiftDef

section GroverShiftMul

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Grover shift matrix `S` is an involution (`S * S = 1`). -/
@[simp]
theorem groverShift_mul_self : groverShift G * groverShift G = 1 := by
  rw [groverShift_def, ← Matrix.map_mul, G.dartReversal_mul_dartReversal,
    Matrix.map_one Complex.ofRealHom rfl rfl]

/-- The square of the Grover shift matrix is the identity (`S ^ 2 = 1`). -/
theorem groverShift_sq : groverShift G ^ 2 = 1 := by rw [sq, groverShift_mul_self]

@[simp, grind =]
theorem groverShift_mulVec_apply (v : G.Dart → ℂ) (a : G.Dart) :
    (groverShift G *ᵥ v) a = v a.symm := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single a.symm (fun b _ hb ↦ by
    have hne : a ≠ b.symm := fun h ↦ hb (by simp [h])
    simp [hne]) (fun h ↦ absurd (Finset.mem_univ a.symm) h)]; simp

/-- The Grover walk time evolution matrix `U = S (2 d^* d - I)`. -/
@[nolint defsWithUnderscore]
noncomputable def groverWalk : Matrix G.Dart G.Dart ℂ :=
  groverShift G * ((2 : ℂ) • ((groverBoundary G)ᴴ * groverBoundary G) - 1)

/-- Definitional expansion of `groverWalk`. -/
theorem groverWalk_def :
    groverWalk G = groverShift G * ((2 : ℂ) • ((groverBoundary G)ᴴ * groverBoundary G) - 1) := by
  rfl

/-- Compatibility bridge identifying `groverWalk G` with the canonical Grover time evolution
matrix `SimpleGraph.groverMatrix` from `PaperLib`. -/
theorem groverWalk_eq_groverMatrix : groverWalk G = G.groverMatrix := by
  ext a b
  rw [groverWalk_def, Matrix.mul_apply, G.groverMatrix_apply_eq_ite]
  rw [Finset.sum_eq_single a.symm (fun c _ hc ↦ by
    have hne : a ≠ c.symm := fun h ↦ hc (by simp [h])
    simp [hne]) (fun h ↦ absurd (Finset.mem_univ a.symm) h)]
  rw [groverShift_apply, Dart.symm_symm]
  simp only [↓reduceIte, one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single b.snd (fun x _ hx ↦ by simp [groverBoundary_apply, hx])
    (fun h ↦ absurd (Finset.mem_univ b.snd) h)]
  rw [groverBoundary_conjTranspose_apply, groverBoundary_apply, dart_snd_symm]
  simp only [↓reduceIte]
  have hsq : ((Real.sqrt (G.degree b.snd) : ℝ) : ℂ) * ((Real.sqrt (G.degree b.snd) : ℝ) : ℂ) =
      (G.degree b.snd : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (G.degree b.snd))
  by_cases hab : a = b.symm
  · have hfst : b.snd = a.fst := by rw [hab]; rfl
    have h1 : a.symm = b := by rw [hab, Dart.symm_symm]
    simp only [eq_true hab, eq_true h1, eq_true hfst, ↓reduceIte]
    rw [div_mul_div_comm, one_mul, hsq]; ring
  · have h1 : a.symm ≠ b := fun h ↦ hab (by rw [← h, Dart.symm_symm])
    by_cases hfst : b.snd = a.fst
    · simp only [eq_false hab, eq_false h1, eq_true hfst, ↓reduceIte]
      rw [div_mul_div_comm, one_mul, hsq]; ring
    · simp only [eq_false hab, eq_false h1, eq_false hfst, ↓reduceIte]; ring

end GroverShiftMul

/-! ### 3. Section 2 — Automorphism Permutation Matrices & Lemma 2.1 -/

section AutomorphismMatrices

/-- Graph automorphisms preserve vertex degrees (`deg(g(x)) = deg(x)`). -/
theorem iso_degree_apply {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (g : G ≃g G) (x : V) : G.degree (g x) = G.degree x :=
  g.toEmbedding.degree_eq_of_neighborSet_subset_range fun y _ ↦ ⟨g.symm y, g.apply_symm_apply y⟩

section VertexPermDef

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- The vertex permutation matrix `M_g ∈ ℂ^{V × V}` associated with an automorphism `g : G ≃g G`,
defined by `(M_g)_{x, y} = δ_{x, g(y)}`. -/
@[nolint defsWithUnderscore]
def vertexPermMatrix (g : G ≃g G) : Matrix V V ℂ :=
  Matrix.of fun x y ↦ if x = g y then 1 else 0

/-- Definitional expansion of `vertexPermMatrix`. -/
theorem vertexPermMatrix_def (g : G ≃g G) :
    vertexPermMatrix G g = Matrix.of fun x y ↦ if x = g y then 1 else 0 := by rfl

@[simp, grind =]
theorem vertexPermMatrix_apply (g : G ≃g G) (x y : V) :
    vertexPermMatrix G g x y = if x = g y then 1 else 0 := by rfl

/-- Transpose identity `M_g^T = M_{g^{-1}}`. -/
@[simp]
theorem vertexPermMatrix_transpose (g : G ≃g G) :
    (vertexPermMatrix G g)ᵀ = vertexPermMatrix G g.symm := by
  ext x y
  have hiff : y = g x ↔ x = g.symm y := ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
  simp [Matrix.transpose_apply, hiff]

/-- Conjugate transpose identity `M_g^* = M_{g^{-1}}`. -/
@[simp]
theorem vertexPermMatrix_conjTranspose (g : G ≃g G) :
    (vertexPermMatrix G g)ᴴ = vertexPermMatrix G g.symm := by
  ext x y
  have hiff : y = g x ↔ x = g.symm y := ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
  simp [Matrix.conjTranspose_apply, hiff]

end VertexPermDef

section VertexPermMul

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Right inverse identity `M_g M_{g^{-1}} = I`. -/
@[simp]
theorem vertexPermMatrix_mul_symm (g : G ≃g G) :
    vertexPermMatrix G g * vertexPermMatrix G g.symm = 1 := by
  ext x y; rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (g.symm x) (fun z _ hz ↦ by
    have hne : x ≠ g z := fun h ↦ hz (by simp [h])
    simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [g.symm.injective.eq_iff]

/-- Left inverse identity `M_{g^{-1}} M_g = I`. -/
@[simp]
theorem symm_mul_vertexPermMatrix (g : G ≃g G) :
    vertexPermMatrix G g.symm * vertexPermMatrix G g = 1 := by
  simpa using vertexPermMatrix_mul_symm G g.symm

/-- Matrix inverse identity `M_g^{-1} = M_{g^{-1}}`. -/
@[simp]
theorem vertexPermMatrix_inv (g : G ≃g G) :
    (vertexPermMatrix G g)⁻¹ = vertexPermMatrix G g.symm :=
  Matrix.inv_eq_right_inv (vertexPermMatrix_mul_symm G g)

/-- Action of `M_g` on standard basis vectors: `M_g e_x = e_{g(x)}`. -/
theorem vertexPermMatrix_mulVec_single (g : G ≃g G) (x : V) :
    vertexPermMatrix G g *ᵥ Pi.single x 1 = Pi.single (g x) 1 := by
  ext y
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x
    (fun z _ hz ↦ by simp [Pi.single_eq_of_ne hz]) (fun h ↦ absurd (Finset.mem_univ x) h)]
  have hiff : y = g x ↔ g x = y := eq_comm
  simp [Pi.single_apply, hiff]

end VertexPermMul

section DartEquivAction

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

private lemma dartEquiv_fst (g : G ≃g G') (a : G.Dart) :
    (g.dartEquiv a).fst = g a.fst := rfl

private lemma dartEquiv_snd (g : G ≃g G') (a : G.Dart) :
    (g.dartEquiv a).snd = g a.snd := rfl

private lemma dartEquiv_symm (g : G ≃g G') :
    g.dartEquiv.symm = g.symm.dartEquiv :=
  Equiv.ext fun _ ↦ rfl

private lemma dartEquiv_dart_symm (g : G ≃g G') (a : G.Dart) :
    g.dartEquiv a.symm = (g.dartEquiv a).symm := by ext <;> rfl

/-- Scoped left action of the automorphism group `G ≃g G` on the symmetric arcs `G.Dart`
via `SimpleGraph.Iso.dartEquiv`. -/
@[nolint defsWithUnderscore]
scoped instance instMulActionAutDart : MulAction (G ≃g G) G.Dart where
  smul g a := g.dartEquiv a
  one_smul a := by ext <;> rfl
  mul_smul g h a := by ext <;> rfl

/-- Unfolding lemma for the scoped automorphism action on `G.Dart`. -/
@[scoped simp]
theorem aut_smul_dart_eq (g : G ≃g G) (a : G.Dart) :
    g • a = g.dartEquiv a := by rfl

private lemma dartEquiv_eq_iff_eq_symm_dartEquiv {V : Type*} {G : SimpleGraph V}
    (g : G ≃g G) (a b : G.Dart) :
    b = g.dartEquiv a ↔ a = g.symm.dartEquiv b := by
  rw [← dartEquiv_symm g, Equiv.eq_symm_apply, eq_comm]

end DartEquivAction

section ArcPermDef

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- The arc permutation matrix `N_{\tilde{g}} ∈ ℂ^{G.Dart × G.Dart}` associated with an
automorphism `g : G ≃g G`, defined by `(N_{\tilde{g}})_{a, b} = δ_{a, \tilde{g}(b)}`. -/
@[nolint defsWithUnderscore]
def arcPermMatrix (g : G ≃g G) : Matrix G.Dart G.Dart ℂ :=
  Matrix.of fun a b ↦ if a = g.dartEquiv b then 1 else 0

/-- Definitional expansion of `arcPermMatrix`. -/
theorem arcPermMatrix_def (g : G ≃g G) :
    arcPermMatrix G g = Matrix.of fun a b ↦ if a = g.dartEquiv b then 1 else 0 := by rfl

@[simp, grind =]
theorem arcPermMatrix_apply (g : G ≃g G) (a b : G.Dart) :
    arcPermMatrix G g a b = if a = g.dartEquiv b then 1 else 0 := by rfl

/-- Transpose identity `N_{\tilde{g}}^T = N_{\tilde{g}^{-1}}`. -/
@[simp]
theorem arcPermMatrix_transpose (g : G ≃g G) :
    (arcPermMatrix G g)ᵀ = arcPermMatrix G g.symm := by
  ext a b
  rw [Matrix.transpose_apply, arcPermMatrix_apply, arcPermMatrix_apply]
  by_cases h1 : b = g.dartEquiv a
  · have h2 := (dartEquiv_eq_iff_eq_symm_dartEquiv g a b).mp h1
    simp only [eq_true h1, eq_true h2, ↓reduceIte]
  · have h2 : a ≠ g.symm.dartEquiv b :=
      fun h2 ↦ h1 ((dartEquiv_eq_iff_eq_symm_dartEquiv g a b).mpr h2)
    simp only [eq_false h1, eq_false h2, ↓reduceIte]

/-- Conjugate transpose identity `N_{\tilde{g}}^* = N_{\tilde{g}^{-1}}`. -/
@[simp]
theorem arcPermMatrix_conjTranspose (g : G ≃g G) :
    (arcPermMatrix G g)ᴴ = arcPermMatrix G g.symm := by
  ext a b
  rw [Matrix.conjTranspose_apply, arcPermMatrix_apply, arcPermMatrix_apply]
  by_cases h1 : b = g.dartEquiv a
  · have h2 := (dartEquiv_eq_iff_eq_symm_dartEquiv g a b).mp h1
    simp only [eq_true h1, eq_true h2, ↓reduceIte, star_one]
  · have h2 : a ≠ g.symm.dartEquiv b :=
      fun h2 ↦ h1 ((dartEquiv_eq_iff_eq_symm_dartEquiv g a b).mpr h2)
    simp only [eq_false h1, eq_false h2, ↓reduceIte, star_zero]

end ArcPermDef

section ArcPermMul

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Right inverse identity `N_{\tilde{g}} N_{\tilde{g}^{-1}} = I`. -/
@[simp]
theorem arcPermMatrix_mul_symm (g : G ≃g G) :
    arcPermMatrix G g * arcPermMatrix G g.symm = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (g.symm.dartEquiv a) (fun c _ hc ↦ by
    have hne : a ≠ g.dartEquiv c := fun h ↦ hc (by
      rw [← dartEquiv_symm g]; exact ((Equiv.symm_apply_eq g.dartEquiv).mpr h).symm)
    rw [arcPermMatrix_apply]; simp only [eq_false hne, ↓reduceIte, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have h1 : a = g.dartEquiv (g.symm.dartEquiv a) := by
    rw [← dartEquiv_symm g]; exact (g.dartEquiv.apply_symm_apply a).symm
  rw [arcPermMatrix_apply]; simp only [eq_true h1, ↓reduceIte, one_mul, arcPermMatrix_apply]
  simp only [g.symm.dartEquiv.injective.eq_iff]

/-- Left inverse identity `N_{\tilde{g}^{-1}} N_{\tilde{g}} = I`. -/
@[simp]
theorem symm_mul_arcPermMatrix (g : G ≃g G) :
    arcPermMatrix G g.symm * arcPermMatrix G g = 1 := by
  simpa using arcPermMatrix_mul_symm G g.symm

/-- Matrix inverse identity `N_{\tilde{g}}^{-1} = N_{\tilde{g}^{-1}}`. -/
@[simp]
theorem arcPermMatrix_inv (g : G ≃g G) :
    (arcPermMatrix G g)⁻¹ = arcPermMatrix G g.symm :=
  Matrix.inv_eq_right_inv (arcPermMatrix_mul_symm G g)

@[simp, grind =]
theorem arcPermMatrix_mulVec_apply (g : G ≃g G) (v : G.Dart → ℂ) (a : G.Dart) :
    (arcPermMatrix G g *ᵥ v) a = v (g.symm.dartEquiv a) := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (g.symm.dartEquiv a) (fun b _ hb ↦ by
    have hne : a ≠ g.dartEquiv b := fun h ↦ hb (by
      rw [← dartEquiv_symm g]; exact ((Equiv.symm_apply_eq g.dartEquiv).mpr h).symm)
    rw [arcPermMatrix_apply]; simp only [eq_false hne, ↓reduceIte, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have h1 : a = g.dartEquiv (g.symm.dartEquiv a) := by
    rw [← dartEquiv_symm g]; exact (g.dartEquiv.apply_symm_apply a).symm
  rw [arcPermMatrix_apply]; simp only [eq_true h1, ↓reduceIte, one_mul]

/-- Action of `N_{\tilde{g}}` on standard basis vectors: `N_{\tilde{g}} e_a = e_{\tilde{g}(a)}`. -/
theorem arcPermMatrix_mulVec_single (g : G ≃g G) (a : G.Dart) :
    arcPermMatrix G g *ᵥ Pi.single a 1 = Pi.single (g.dartEquiv a) 1 := by
  ext b
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a
    (fun c _ hc ↦ by simp [Pi.single_eq_of_ne hc]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  rw [arcPermMatrix_apply, Pi.single_eq_same, mul_one, Pi.single_apply, eq_comm]

/-- Intertwining relation `d N_{\tilde{g}} = M_g d` between the Grover boundary matrix and the
vertex and arc permutation matrices induced by a graph automorphism `g`. -/
theorem groverBoundary_mul_arcPermMatrix (g : G ≃g G) :
    groverBoundary G * arcPermMatrix G g = vertexPermMatrix G g * groverBoundary G := by
  ext x b; rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs : (∑ a : G.Dart, groverBoundary G x a * arcPermMatrix G g a b) =
      groverBoundary G x (g.dartEquiv b) := by
    rw [Finset.sum_eq_single (g.dartEquiv b) (fun a _ ha ↦ by
      rw [arcPermMatrix_apply]; simp only [eq_false ha, ↓reduceIte, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [arcPermMatrix_apply]; simp only [↓reduceIte, mul_one]
  have hrhs : (∑ y : V, vertexPermMatrix G g x y * groverBoundary G y b) =
      groverBoundary G (g.symm x) b := by
    rw [Finset.sum_eq_single (g.symm x) (fun y _ hy ↦ by
      have hne : x ≠ g y := fun h ↦ hy (by simp [h])
      simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  rw [hlhs, hrhs, groverBoundary_apply, groverBoundary_apply, dartEquiv_snd,
    iso_degree_apply g.symm x]
  have hiff : x = g b.snd ↔ g.symm x = b.snd := ⟨fun h ↦ by simp [h], fun h ↦ by simp [← h]⟩
  simp [hiff]

/-- Conjugate transpose intertwining relation `d^* M_g = N_{\tilde{g}} d^*`. -/
theorem groverBoundary_conjTranspose_mul_vertexPermMatrix (g : G ≃g G) :
    (groverBoundary G)ᴴ * vertexPermMatrix G g = arcPermMatrix G g * (groverBoundary G)ᴴ := by
  have h := congrArg Matrix.conjTranspose (groverBoundary_mul_arcPermMatrix G g.symm)
  simpa [Matrix.conjTranspose_mul] using h.symm

/-- Commutation relation `S N_{\tilde{g}} = N_{\tilde{g}} S` between the Grover shift matrix and
the arc permutation matrix induced by a graph automorphism `g`. -/
theorem groverShift_mul_arcPermMatrix (g : G ≃g G) :
    groverShift G * arcPermMatrix G g = arcPermMatrix G g * groverShift G := by
  ext a b; rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs : (∑ c : G.Dart, groverShift G a c * arcPermMatrix G g c b) =
      arcPermMatrix G g a.symm b := by
    rw [Finset.sum_eq_single a.symm (fun c _ hc ↦ by
      have hne : a ≠ c.symm := fun h ↦ hc (by simp [h])
      simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hrhs : (∑ c : G.Dart, arcPermMatrix G g a c * groverShift G c b) =
      arcPermMatrix G g a b.symm := by
    rw [Finset.sum_eq_single b.symm (fun c _ hc ↦ by simp [hc])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  rw [hlhs, hrhs, arcPermMatrix_apply, arcPermMatrix_apply, dartEquiv_dart_symm]
  have hiff : a.symm = g.dartEquiv b ↔ a = (g.dartEquiv b).symm :=
    ⟨fun h ↦ by simpa using congrArg Dart.symm h, fun h ↦ by simpa using congrArg Dart.symm h⟩
  by_cases h1 : a.symm = g.dartEquiv b
  · have h2 := hiff.mp h1
    simp only [eq_true h1, eq_true h2, ↓reduceIte]
  · have h2 : a ≠ (g.dartEquiv b).symm := fun h2 ↦ h1 (hiff.mpr h2)
    simp only [eq_false h1, eq_false h2, ↓reduceIte]

/-- Combined intertwining and commutation relations `d N_{\tilde{g}} = M_g d` and
`S N_{\tilde{g}} = N_{\tilde{g}} S` for a graph automorphism `g : G ≃g G`. -/
theorem groverBoundary_and_groverShift_mul_arcPermMatrix (g : G ≃g G) :
    groverBoundary G * arcPermMatrix G g = vertexPermMatrix G g * groverBoundary G ∧
      groverShift G * arcPermMatrix G g = arcPermMatrix G g * groverShift G :=
  ⟨groverBoundary_mul_arcPermMatrix G g, groverShift_mul_arcPermMatrix G g⟩

end ArcPermMul

end AutomorphismMatrices

end Papers.arxiv_2604_19134
