module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie Favreau, Yan Gerard, Pascal
   Lafourcade, Léo Robert, "Lozenge Tiling by Computing Distances", arXiv:2603.02476,
   https://arxiv.org/abs/2603.02476. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02476.SimpleConnectivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Discrete Green's Theorem, Punctured Regions, and Boundary Connectedness

This module establishes the discrete homology properties of simply connected regions on the
triangular grid $\triangle$:

- the dual horizontal ray $1$-cochain `dualRayCochain` detecting holes in regions;
- a concrete witness `puncturedHexagon_not_isSimplyConnected` showing that a punctured hexagon
  with a missing unit triangle (cf. Fig. `excluded`, `main.tex:572-577`) is not simply connected;
- discrete Green's theorem on $\triangle$ (every finitely supported $1$-cycle is the unique
  boundary of a finitely supported $2$-chain);
- `boundary_connected_of_isSimplyConnected`: every finite simply connected region $R \subseteq
  \triangle$ has a connected boundary graph $(V(\partial R), \partial R)$, which guarantees that
  boundary heights are uniquely determined up to an additive constant in Thurston's algorithm
  and the advancing surface algorithm (Sections 5.2–5.3).

## Main definitions

- `Papers.arxiv_2603_02476.dualRayCochain`: dual horizontal ray $1$-cochain starting at a
  triangle $t_0$.
- `Papers.arxiv_2603_02476.BoundaryWalk`: edge-walks restricted to $\partial R$.

## Main results

- `Papers.arxiv_2603_02476.puncturedHexagon_not_isSimplyConnected`: regions with holes are not
  simply connected.
- `Papers.arxiv_2603_02476.boundary_connected_of_isSimplyConnected`: connectedness of
  $\partial R$ for every finite simply connected region $R$.
-/

public section

namespace Papers.arxiv_2603_02476

/-- The dual horizontal ray 1-cochain `η_{t₀}` starting at a unit triangle `t₀`: takes value `1`
on the alternating diagonal/vertical edges strictly to the right of `t₀` in its horizontal strip,
and `0` elsewhere. It satisfies `η_{t₀}(∂t) = ±1` if `t = t₀` and `0` for every `t ≠ t₀`. -/
def dualRayCochain (t₀ : TriFace) (e : PosEdge) : ℤ :=
  match t₀.orient, e.dir with
  | .down, .e3 =>
      if e.tgt.b = t₀.base.b ∧ t₀.base.a ≤ e.tgt.a then 1 else 0
  | .down, .e2 =>
      if e.src.b = t₀.base.b ∧ t₀.base.a < e.src.a then -1 else 0
  | .up, .e3 =>
      if e.tgt.b = t₀.base.b ∧ t₀.base.a < e.tgt.a then 1 else 0
  | .up, .e2 =>
      if e.src.b = t₀.base.b ∧ t₀.base.a < e.src.a then -1 else 0
  | _, .e1 => 0

theorem dualRayCochain_triangle_sum (t₀ t : TriFace) :
    dualRayCochain t₀ (t.edge .e1) + dualRayCochain t₀ (t.edge .e2) +
      dualRayCochain t₀ (t.edge .e3) =
    if t = t₀ then (match t₀.orient with | .down => 1 | .up => -1) else 0 := by
  rcases t₀ with ⟨⟨a₀, b₀⟩, o₀⟩
  rcases t with ⟨⟨a, b⟩, o⟩
  cases o₀ <;> cases o <;>
    simp only [dualRayCochain, TriFace.edge_up_e1, TriFace.edge_up_e2, TriFace.edge_up_e3,
      TriFace.edge_down_e1, TriFace.edge_down_e2, TriFace.edge_down_e3, PosEdge.tgt_eq_step,
        TriVertex.step_e3, TriFace.mk.injEq,
          TriVertex.mk.injEq, reduceCtorEq, and_false, ↓reduceIte, and_true] <;>
    split_ifs <;> omega

theorem dualRayCochain_closed_off {R : Region} {t₀ : TriFace} (ht₀ : t₀ ∉ R.triangles) :
    IsClosedCochain R (dualRayCochain t₀) := by
  intro t ht
  rw [dualRayCochain_triangle_sum]
  have hne : t ≠ t₀ := fun h => ht₀ (h ▸ ht)
  simp [hne]

/-- The punctured hexagon `⬡_2 \ {⟨(0, 0), .up⟩}` (a region with a hole, cf. Fig. `excluded`,
`main.tex:572-577`) is **not** simply connected. -/
theorem puncturedHexagon_not_isSimplyConnected :
    ¬ (Region.mk ((hexagon 2).triangles \ {⟨⟨0, 0⟩, .up⟩})).IsSimplyConnected := by
  intro hsc
  let R : Region := ⟨(hexagon 2).triangles \ {⟨⟨0, 0⟩, .up⟩}⟩
  let t₀ : TriFace := ⟨⟨0, 0⟩, .up⟩
  have ht₀ : t₀ ∉ R.triangles := fun h => h.2 rfl
  have h1 : t₀.edge .e1 ∈ R.edges := by
    right
    refine ⟨?_, by simp [t₀]⟩
    simp only [t₀, TriFace.edge_up_e1,
      PosEdge.downTriangle_e1,
          mem_hexagon_down_iff]
    omega
  have h2 : t₀.edge .e2 ∈ R.edges := by
    right
    refine ⟨?_, by simp [t₀]⟩
    simp only [t₀, TriFace.edge_up_e2,
      PosEdge.downTriangle_e2,
          mem_hexagon_down_iff]
    omega
  have h3 : t₀.edge .e3 ∈ R.edges := by
    right
    refine ⟨?_, by simp [t₀]⟩
    simp only [t₀, TriFace.edge_up_e3, PosEdge.downTriangle_e3, mem_hexagon_down_iff]
    omega
  have hs1 : (t₀.edge .e1).src = ⟨0, 0⟩ := by simp [t₀]
  have ht1 : (t₀.edge .e1).tgt = ⟨1, 0⟩ := by simp [t₀]
  have hs2 : (t₀.edge .e2).src = ⟨1, 0⟩ := by simp [t₀]
  have ht2 : (t₀.edge .e2).tgt = ⟨1, 1⟩ := by simp [t₀]
  have hs3 : (t₀.edge .e3).src = ⟨1, 1⟩ := by simp [t₀]
  have ht3 : (t₀.edge .e3).tgt = ⟨0, 0⟩ := by simp [t₀]
  let s1 : GridStep R ⟨0, 0⟩ ⟨1, 0⟩ := .fwd (t₀.edge .e1) h1 hs1 ht1
  let s2 : GridStep R ⟨1, 0⟩ ⟨1, 1⟩ := .fwd (t₀.edge .e2) h2 hs2 ht2
  let s3 : GridStep R ⟨1, 1⟩ ⟨0, 0⟩ := .fwd (t₀.edge .e3) h3 hs3 ht3
  let loop : GridWalk R ⟨0, 0⟩ ⟨0, 0⟩ := .cons s1 (.cons s2 (.cons s3 (.nil ⟨0, 0⟩)))
  have h0 := cochainIntegral_eq_of_homotopic (dualRayCochain_closed_off ht₀)
    (hsc.simplyConnected loop)
  have hval : cochainIntegral (dualRayCochain t₀) loop = -1 := by
    dsimp only [loop, s1, s2, s3]
    rw [cochainIntegral_cons_fwd, cochainIntegral_cons_fwd, cochainIntegral_cons_fwd,
      cochainIntegral_nil]
    have hsum : dualRayCochain t₀ (t₀.edge .e1) + dualRayCochain t₀ (t₀.edge .e2) +
        dualRayCochain t₀ (t₀.edge .e3) = -1 := by
      simpa [t₀] using dualRayCochain_triangle_sum t₀ t₀
    omega
  simp only [cochainIntegral_nil] at h0
  omega

/-! ### Discrete Green's Theorem and boundary connectedness -/

/-- A walk using only boundary edges of `R`. -/
inductive BoundaryWalk (R : Region) : TriVertex → TriVertex → Type
  | nil (u : TriVertex) : BoundaryWalk R u u
  | fwd {u v w : TriVertex} (e : PosEdge) (he : e ∈ R.boundaryEdges)
      (h1 : e.src = u) (h2 : e.tgt = v) (p : BoundaryWalk R v w) : BoundaryWalk R u w
  | bwd {u v w : TriVertex} (e : PosEdge) (he : e ∈ R.boundaryEdges)
      (h1 : e.tgt = u) (h2 : e.src = v) (p : BoundaryWalk R v w) : BoundaryWalk R u w

/-- Signed boundary `∂f` of an integer-valued 2-chain `f : TriFace → ℤ`. -/
private def boundary2 (f : TriFace → ℤ) (e : PosEdge) : ℤ :=
  f e.upTriangle - f e.downTriangle

/-- Signed boundary `∂γ` (net incoming minus outgoing flow at vertex `v`) of a 1-chain
`γ : PosEdge → ℤ`. -/
private def boundary1 (γ : PosEdge → ℤ) (v : TriVertex) : ℤ :=
  (γ ⟨v.stepBack .e1, .e1⟩ + γ ⟨v.stepBack .e2, .e2⟩ + γ ⟨v.stepBack .e3, .e3⟩) -
  (γ ⟨v, .e1⟩ + γ ⟨v, .e2⟩ + γ ⟨v, .e3⟩)

private theorem boundary1_boundary2 (f : TriFace → ℤ) (v : TriVertex) :
    boundary1 (boundary2 f) v = 0 := by
  simp only [boundary1, boundary2, PosEdge.upTriangle_e1, PosEdge.upTriangle_e2,
    PosEdge.upTriangle_e3, PosEdge.downTriangle_e1, PosEdge.downTriangle_e2,
      PosEdge.downTriangle_e3,
        TriVertex.stepBack_e1, TriVertex.stepBack_e2, TriVertex.stepBack_e3]
  rcases v with ⟨a, b⟩
  have h1 : TriVertex.mk (a + 1 - 1) (b + 1 - 1) = ⟨a, b⟩ := by ext <;> dsimp <;> omega
  simp only [h1]
  omega

/-- Finite horizontal ray sum constructing the discrete Green's theorem primitive `f` of a
finitely supported 1-cycle `γ` supported inside `a < M`. -/
private def greenPrimitive (γ : PosEdge → ℤ) (M : ℕ) (t : TriFace) : ℤ :=
  let a := t.base.a
  let b := t.base.b
  let ks : Finset ℤ := Finset.Icc a (M : ℤ)
  match t.orient with
  | .down =>
      ∑ k ∈ ks, (γ ⟨⟨k + 1, b + 1⟩, .e3⟩ - if k = a then 0 else γ ⟨⟨k, b⟩, .e2⟩)
  | .up =>
      ∑ k ∈ ks, ((if k = a then 0 else γ ⟨⟨k + 1, b + 1⟩, .e3⟩) -
        (if k = a then 0 else γ ⟨⟨k, b⟩, .e2⟩))

private theorem greenPrimitive_zero_right {γ : PosEdge → ℤ} {M : ℕ}
    {t : TriFace} (ht : (M : ℤ) < t.base.a) : greenPrimitive γ M t = 0 := by
  rcases t with ⟨⟨a, b⟩, o⟩
  dsimp only at ht
  have hemp : Finset.Icc a (M : ℤ) = ∅ := Finset.Icc_eq_empty (by omega)
  cases o <;> simp [greenPrimitive, hemp]

private theorem greenPrimitive_step_diag {γ : PosEdge → ℤ} {M : ℕ}
    (hsupp : ∀ e : PosEdge, γ e ≠ 0 → e.src.a < M ∧ e.tgt.a < M)
    (a b : ℤ) :
    greenPrimitive γ M ⟨⟨a, b⟩, .up⟩ - greenPrimitive γ M ⟨⟨a, b⟩, .down⟩ =
      -γ ⟨⟨a + 1, b + 1⟩, .e3⟩ := by
  by_cases ha : a ≤ (M : ℤ)
  · simp only [greenPrimitive]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.Icc a (M : ℤ),
        ((if k = a then 0 else γ ⟨⟨k + 1, b + 1⟩, .e3⟩) -
          (if k = a then 0 else γ ⟨⟨k, b⟩, .e2⟩)) -
        (γ ⟨⟨k + 1, b + 1⟩, .e3⟩ - if k = a then 0 else γ ⟨⟨k, b⟩, .e2⟩) =
        if k = a then -γ ⟨⟨a + 1, b + 1⟩, .e3⟩ else 0 := by
      intro k _
      split_ifs with h <;> subst_vars <;> omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_Icc, ha]
  · have hzero : γ ⟨⟨a + 1, b + 1⟩, .e3⟩ = 0 := by
      by_contra hne
      have := hsupp _ hne
      simp only [PosEdge.tgt_eq_step,
        TriVertex.step_e3] at this
      omega
    rw [greenPrimitive_zero_right (by dsimp only; omega),
      greenPrimitive_zero_right (by dsimp only; omega), hzero]
    omega

private theorem greenPrimitive_step_vert {γ : PosEdge → ℤ} {M : ℕ}
    (hsupp : ∀ e : PosEdge, γ e ≠ 0 → e.src.a < M ∧ e.tgt.a < M)
    (a b : ℤ) :
    greenPrimitive γ M ⟨⟨a - 1, b⟩, .up⟩ - greenPrimitive γ M ⟨⟨a, b⟩, .down⟩ =
      -γ ⟨⟨a, b⟩, .e2⟩ := by
  by_cases ha : a ≤ (M : ℤ)
  · simp only [greenPrimitive]
    have hsplit : Finset.Icc (a - 1) (M : ℤ) = insert (a - 1) (Finset.Icc a (M : ℤ)) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnotmem : a - 1 ∉ Finset.Icc a (M : ℤ) := by simp [Finset.mem_Icc]
    rw [hsplit, Finset.sum_insert hnotmem]
    simp only [↓reduceIte, sub_self, zero_add]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.Icc a (M : ℤ),
        ((if k = a - 1 then 0 else γ ⟨⟨k + 1, b + 1⟩, .e3⟩) -
          (if k = a - 1 then 0 else γ ⟨⟨k, b⟩, .e2⟩)) -
        (γ ⟨⟨k + 1, b + 1⟩, .e3⟩ - if k = a then 0 else γ ⟨⟨k, b⟩, .e2⟩) =
        if k = a then -γ ⟨⟨a, b⟩, .e2⟩ else 0 := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hne : k ≠ a - 1 := by omega
      simp only [hne, ↓reduceIte]
      split_ifs with h <;> subst_vars <;> omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_Icc, ha]
  · have hzero : γ ⟨⟨a, b⟩, .e2⟩ = 0 := by
      by_contra hne
      have := hsupp _ hne
      dsimp only at this; omega
    by_cases ha1 : a - 1 = (M : ℤ)
    · have h2 : greenPrimitive γ M ⟨⟨a, b⟩, .down⟩ = 0 :=
        greenPrimitive_zero_right (by dsimp only; omega)
      rw [h2, hzero]
      simp only [greenPrimitive]
      have : Finset.Icc (a - 1) (M : ℤ) = {a - 1} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [this, Finset.sum_singleton]
      simp
    · rw [greenPrimitive_zero_right (by dsimp only; omega),
        greenPrimitive_zero_right (by dsimp only; omega), hzero]
      omega

private theorem greenPrimitive_step_horiz {γ : PosEdge → ℤ} {M : ℕ}
    (hcyc : ∀ v, boundary1 γ v = 0)
    (hsupp : ∀ e : PosEdge, γ e ≠ 0 → e.src.a < M ∧ e.tgt.a < M)
    (a b : ℤ) :
    greenPrimitive γ M ⟨⟨a, b⟩, .up⟩ - greenPrimitive γ M ⟨⟨a, b - 1⟩, .down⟩ =
      -γ ⟨⟨a, b⟩, .e1⟩ := by
  by_cases ha : a ≤ (M : ℤ)
  · have hsum0 : ∑ k ∈ Finset.Icc (a + 1) (M : ℤ), boundary1 γ ⟨k, b⟩ = 0 :=
      Finset.sum_eq_zero fun k _ => hcyc ⟨k, b⟩
    have htele : ∑ k ∈ Finset.Icc (a + 1) (M : ℤ),
        (γ ⟨⟨k - 1, b⟩, .e1⟩ - γ ⟨⟨k, b⟩, .e1⟩) =
        γ ⟨⟨a, b⟩, .e1⟩ - γ ⟨⟨(M : ℤ), b⟩, .e1⟩ := by
      have hgen : ∀ (n : ℕ), ∑ k ∈ Finset.Icc (a + 1) (a + n),
          (γ ⟨⟨k - 1, b⟩, .e1⟩ - γ ⟨⟨k, b⟩, .e1⟩) =
          γ ⟨⟨a, b⟩, .e1⟩ - γ ⟨⟨a + n, b⟩, .e1⟩ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hsplit : Finset.Icc (a + 1) (a + ((n + 1 : ℕ) : ℤ)) =
              insert (a + n + 1) (Finset.Icc (a + 1) (a + n)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnm : a + n + 1 ∉ Finset.Icc (a + 1) (a + (n : ℤ)) := by
            simp only [Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert hnm, ih]
          have hsub : a + (n : ℤ) + 1 - 1 = a + n := by omega
          have hcast : a + ((n + 1 : ℕ) : ℤ) = a + n + 1 := by omega
          rw [hsub, hcast]; omega
      have hspec := hgen ((M : ℤ) - a).toNat
      have hMa : a + (((M : ℤ) - a).toNat : ℤ) = (M : ℤ) := by omega
      rwa [hMa] at hspec
    have hM0 : γ ⟨⟨(M : ℤ), b⟩, .e1⟩ = 0 := by
      by_contra hne; have := hsupp _ hne; dsimp only at this; omega
    have hM2 : γ ⟨⟨(M : ℤ) + 1, b⟩, .e3⟩ = 0 := by
      by_contra hne; have := hsupp _ hne; dsimp only at this; omega
    have hsplit : Finset.Icc a (M : ℤ) = insert a (Finset.Icc (a + 1) (M : ℤ)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : a ∉ Finset.Icc (a + 1) (M : ℤ) := by simp [Finset.mem_Icc]
    have hdiff : greenPrimitive γ M ⟨⟨a, b⟩, .up⟩ - greenPrimitive γ M ⟨⟨a, b - 1⟩, .down⟩ =
        ∑ k ∈ Finset.Icc (a + 1) (M : ℤ),
          ((γ ⟨⟨k + 1, b + 1⟩, .e3⟩ - γ ⟨⟨k, b⟩, .e2⟩) -
           (γ ⟨⟨k + 1, b⟩, .e3⟩ - γ ⟨⟨k, b - 1⟩, .e2⟩)) -
        γ ⟨⟨a + 1, b⟩, .e3⟩ := by
      simp only [greenPrimitive]
      rw [hsplit, Finset.sum_insert hnm, Finset.sum_insert hnm]
      simp only [↓reduceIte, sub_self, zero_add, sub_zero]
      have hb1 : b - 1 + 1 = b := by omega
      rw [hb1]
      have hcongr1 : ∑ x ∈ Finset.Icc (a + 1) (M : ℤ),
          ((if x = a then 0 else γ ⟨⟨x + 1, b + 1⟩, .e3⟩) -
            if x = a then 0 else γ ⟨⟨x, b⟩, .e2⟩) =
          ∑ x ∈ Finset.Icc (a + 1) (M : ℤ),
            (γ ⟨⟨x + 1, b + 1⟩, .e3⟩ - γ ⟨⟨x, b⟩, .e2⟩) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        have hne : k ≠ a := by omega
        simp [hne]
      have hcongr2 : ∑ x ∈ Finset.Icc (a + 1) (M : ℤ),
          (γ ⟨⟨x + 1, b⟩, .e3⟩ - if x = a then 0 else γ ⟨⟨x, b - 1⟩, .e2⟩) =
          ∑ x ∈ Finset.Icc (a + 1) (M : ℤ),
            (γ ⟨⟨x + 1, b⟩, .e3⟩ - γ ⟨⟨x, b - 1⟩, .e2⟩) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        have hne : k ≠ a := by omega
        simp [hne]
      rw [hcongr1, hcongr2]
      simp only [Finset.sum_sub_distrib]
      ring
    have hshift_e3 : ∑ k ∈ Finset.Icc (a + 1) (M : ℤ),
        (γ ⟨⟨k + 1, b + 1⟩, .e3⟩ - γ ⟨⟨k + 1, b⟩, .e3⟩) - γ ⟨⟨a + 1, b⟩, .e3⟩ =
        ∑ k ∈ Finset.Icc (a + 1) (M : ℤ),
          (γ ⟨⟨k + 1, b + 1⟩, .e3⟩ - γ ⟨⟨k, b⟩, .e3⟩) := by
      have hgen : ∀ (n : ℕ),
          (∑ k ∈ Finset.Icc (a + 1) (a + n), γ ⟨⟨k + 1, b⟩, .e3⟩) + γ ⟨⟨a + 1, b⟩, .e3⟩ =
          (∑ k ∈ Finset.Icc (a + 1) (a + n), γ ⟨⟨k, b⟩, .e3⟩) + γ ⟨⟨a + n + 1, b⟩, .e3⟩ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hsp : Finset.Icc (a + 1) (a + ((n + 1 : ℕ) : ℤ)) =
              insert (a + n + 1) (Finset.Icc (a + 1) (a + n)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnm' : a + n + 1 ∉ Finset.Icc (a + 1) (a + (n : ℤ)) := by
            simp only [Finset.mem_Icc]; omega
          rw [hsp, Finset.sum_insert hnm', Finset.sum_insert hnm']
          have hcast : a + ((n + 1 : ℕ) : ℤ) + 1 = a + n + 1 + 1 := by omega
          rw [hcast]; omega
      have hspec := hgen ((M : ℤ) - a).toNat
      have hMa : a + (((M : ℤ) - a).toNat : ℤ) = (M : ℤ) := by omega
      rw [hMa, hM2, add_zero] at hspec
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      omega
    have hbd_expand : ∑ k ∈ Finset.Icc (a + 1) (M : ℤ), boundary1 γ ⟨k, b⟩ =
        (∑ k ∈ Finset.Icc (a + 1) (M : ℤ), (γ ⟨⟨k - 1, b⟩, .e1⟩ - γ ⟨⟨k, b⟩, .e1⟩)) +
        (∑ k ∈ Finset.Icc (a + 1) (M : ℤ),
          ((γ ⟨⟨k + 1, b + 1⟩, .e3⟩ - γ ⟨⟨k, b⟩, .e3⟩) +
           (γ ⟨⟨k, b - 1⟩, .e2⟩ - γ ⟨⟨k, b⟩, .e2⟩))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [boundary1, TriVertex.stepBack_e1, TriVertex.stepBack_e2, TriVertex.stepBack_e3]
      omega
    rw [hdiff]
    have hrearr : ∑ k ∈ Finset.Icc (a + 1) (M : ℤ),
        ((γ ⟨⟨k + 1, b + 1⟩, .e3⟩ - γ ⟨⟨k, b⟩, .e2⟩) -
         (γ ⟨⟨k + 1, b⟩, .e3⟩ - γ ⟨⟨k, b - 1⟩, .e2⟩)) =
        (∑ k ∈ Finset.Icc (a + 1) (M : ℤ), (γ ⟨⟨k + 1, b + 1⟩, .e3⟩ - γ ⟨⟨k + 1, b⟩, .e3⟩)) +
        (∑ k ∈ Finset.Icc (a + 1) (M : ℤ), (γ ⟨⟨k, b - 1⟩, .e2⟩ - γ ⟨⟨k, b⟩, .e2⟩)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by omega
    rw [hrearr]
    rw [hsum0, htele, hM0, sub_zero, Finset.sum_add_distrib] at hbd_expand
    omega
  · have hzero : γ ⟨⟨a, b⟩, .e1⟩ = 0 := by
      by_contra hne; have := hsupp _ hne; dsimp only at this; omega
    rw [greenPrimitive_zero_right (by dsimp only; omega),
      greenPrimitive_zero_right (by dsimp only; omega), hzero]
    omega

/-- **Discrete Green's Theorem** on `△`: every finitely supported 1-cycle `γ` has a unique
finitely supported 2-chain primitive with boundary `γ`. -/
private theorem discrete_green_boundary {γ : PosEdge → ℤ} {M : ℕ}
    (hcyc : ∀ v, boundary1 γ v = 0)
    (hsupp : ∀ e : PosEdge, γ e ≠ 0 → e.src.a < M ∧ e.tgt.a < M) :
    ∀ e : PosEdge, boundary2 (fun t => -greenPrimitive γ M t) e = γ e := by
  rintro ⟨⟨a, b⟩, d⟩
  cases d
  · simp only [boundary2, PosEdge.upTriangle_e1,
    PosEdge.downTriangle_e1]
    have := greenPrimitive_step_horiz hcyc hsupp a b; omega
  · simp only [boundary2, PosEdge.upTriangle_e2,
    PosEdge.downTriangle_e2]
    have := greenPrimitive_step_vert hsupp a b; omega
  · simp only [boundary2, PosEdge.upTriangle_e3,
    PosEdge.downTriangle_e3]
    have := greenPrimitive_step_diag hsupp (a - 1) (b - 1)
    have h1 : a - 1 + 1 = a := by omega
    have h2 : b - 1 + 1 = b := by omega
    rw [h1, h2] at this; omega

/-- Uniqueness of finitely supported 2-chains with the same boundary. -/
private theorem eq_of_boundary2_eq {f₁ f₂ : TriFace → ℤ} {M : ℕ}
    (hf1 : ∀ t : TriFace, (M : ℤ) < t.base.a → f₁ t = 0)
    (hf2 : ∀ t : TriFace, (M : ℤ) < t.base.a → f₂ t = 0)
    (hbd : ∀ e : PosEdge, boundary2 f₁ e = boundary2 f₂ e) :
    ∀ t : TriFace, f₁ t = f₂ t := by
  intro t
  suffices h : ∀ (d : ℕ) (a b : ℤ), (M : ℤ) + 1 - a ≤ d →
      f₁ ⟨⟨a, b⟩, .up⟩ = f₂ ⟨⟨a, b⟩, .up⟩ ∧ f₁ ⟨⟨a, b⟩, .down⟩ = f₂ ⟨⟨a, b⟩, .down⟩ by
    rcases t with ⟨⟨a, b⟩, o⟩
    have := h ((M : ℤ) + 1 - a).toNat a b (by omega)
    cases o <;> [exact this.1; exact this.2]
  intro d
  induction d with
  | zero =>
    intro a b hle
    exact ⟨by rw [hf1 _ (by dsimp only; omega), hf2 _ (by dsimp only; omega)],
           by rw [hf1 _ (by dsimp only; omega), hf2 _ (by dsimp only; omega)]⟩
  | succ d ih =>
    intro a b hle
    have hnext := ih (a + 1) b (by omega)
    have hvert := hbd ⟨⟨a + 1, b⟩, .e2⟩
    simp only [boundary2, PosEdge.upTriangle_e2,
      PosEdge.downTriangle_e2] at hvert
    have hsub : a + 1 - 1 = a := by omega
    rw [hsub] at hvert
    have hup : f₁ ⟨⟨a, b⟩, .up⟩ = f₂ ⟨⟨a, b⟩, .up⟩ := by omega
    have hdiag := hbd ⟨⟨a + 1, b + 1⟩, .e3⟩
    simp only [boundary2, PosEdge.upTriangle_e3,
      PosEdge.downTriangle_e3] at hdiag
    have hsubb : b + 1 - 1 = b := by omega
    rw [hsub, hsubb] at hdiag
    exact ⟨hup, by omega⟩

/-- Pairing a finite-support 1-chain `γ` against a closed 1-cochain `ω` on a simply connected
region `R` yields `0` whenever `γ` is a 1-cycle supported on `R¹`. -/
private theorem cycle_pairing_eq_zero {R : Region} (hR : R.IsSimplyConnected)
    {ω : PosEdge → ℤ} (hω : IsClosedCochain R ω)
    {E : Finset PosEdge} (hE : ∀ e ∈ E, e ∈ R.edges)
    {γ : PosEdge → ℤ} (hsupp : ∀ e, γ e ≠ 0 → e ∈ E) (hcyc : ∀ v, boundary1 γ v = 0) :
    ∑ e ∈ E, γ e * ω e = 0 := by
  obtain ⟨v₀, hv₀⟩ := hR.vertices_nonempty
  obtain ⟨h, _, hdiff⟩ := exists_potential_of_closed_cochain hR hω hv₀ 0
  have hterm : ∑ e ∈ E, γ e * ω e = ∑ e ∈ E, γ e * (h e.tgt - h e.src) :=
    Finset.sum_congr rfl fun e he => by rw [hdiff e (hE e he)]
  rw [hterm]
  let V : Finset TriVertex := E.image PosEdge.src ∪ E.image PosEdge.tgt
  have hsum_v : ∑ v ∈ V, h v * boundary1 γ v = 0 :=
    Finset.sum_eq_zero fun v _ => by rw [hcyc v, mul_zero]
  have hident : ∑ e ∈ E, γ e * (h e.tgt - h e.src) = ∑ v ∈ V, h v * boundary1 γ v := by
    have h1 : ∑ e ∈ E, γ e * (h e.tgt - h e.src) =
        (∑ e ∈ E, γ e * h e.tgt) - (∑ e ∈ E, γ e * h e.src) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    have h2 : ∑ v ∈ V, h v * boundary1 γ v =
        (∑ v ∈ V, h v * (γ ⟨v.stepBack .e1, .e1⟩ + γ ⟨v.stepBack .e2, .e2⟩ +
          γ ⟨v.stepBack .e3, .e3⟩)) -
        (∑ v ∈ V, h v * (γ ⟨v, .e1⟩ + γ ⟨v, .e2⟩ + γ ⟨v, .e3⟩)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by simp only [boundary1]; ring
    rw [h1, h2]
    have hA : ∑ e ∈ E, γ e * h e.tgt =
        ∑ v ∈ V, h v * (γ ⟨v.stepBack .e1, .e1⟩ + γ ⟨v.stepBack .e2, .e2⟩ +
          γ ⟨v.stepBack .e3, .e3⟩) := by
      have hdir : ∀ d : Dir, ∑ e ∈ E.filter (fun e => e.dir = d), γ e * h e.tgt =
          ∑ v ∈ V, h v * γ ⟨v.stepBack d, d⟩ := by
        intro d
        symm
        refine Finset.sum_bij_ne_zero (fun v _ _ => ⟨v.stepBack d, d⟩) ?_ ?_ ?_ ?_
        · intro v _ hne
          have hgn : γ ⟨v.stepBack d, d⟩ ≠ 0 := fun h0 => hne (by simp [h0])
          exact Finset.mem_filter.mpr ⟨hsupp _ hgn, rfl⟩
        · intro v₁ _ _ v₂ _ _ heq
          have := congrArg (fun x => TriVertex.step x d) (congrArg PosEdge.src heq)
          simpa using this
        · intro e he hne
          obtain ⟨heE, hdir⟩ := Finset.mem_filter.mp he
          refine ⟨e.tgt, Finset.mem_union_right _ (Finset.mem_image_of_mem _ heE), ?_, ?_⟩
          · have hsrc : e.tgt.stepBack d = e.src := by
              rw [← hdir]; exact TriVertex.stepBack_step _ _
            have heq : PosEdge.mk (e.tgt.stepBack d) d = e := PosEdge.ext hsrc hdir.symm
            rw [heq]; intro h0; exact hne (by rw [mul_comm]; exact h0)
          · exact PosEdge.ext (by rw [← hdir]; exact TriVertex.stepBack_step _ _) hdir.symm
        · intro v _ _
          have htgt : (PosEdge.mk (v.stepBack d) d).tgt = v := TriVertex.step_stepBack v d
          rw [htgt, mul_comm]
      have hpart : ∑ e ∈ E, γ e * h e.tgt =
          (∑ e ∈ E.filter (fun e => e.dir = .e1), γ e * h e.tgt) +
          (∑ e ∈ E.filter (fun e => e.dir = .e2), γ e * h e.tgt) +
          (∑ e ∈ E.filter (fun e => e.dir = .e3), γ e * h e.tgt) := by
        have hunion : E = (E.filter (fun e => e.dir = .e1) ∪ E.filter (fun e => e.dir = .e2)) ∪
            E.filter (fun e => e.dir = .e3) := by
          ext e; rcases e with ⟨v, d⟩; cases d <;> simp
        conv_lhs => rw [hunion]
        rw [Finset.sum_union, Finset.sum_union]
        · rw [Finset.disjoint_left]; intro e h1 h2; simp only [Finset.mem_filter] at h1 h2
          rw [h1.2] at h2; cases h2.2
        · rw [Finset.disjoint_left]; intro e h1 h2
          simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
          rcases h1 with h1 | h1 <;> (rw [h1.2] at h2; cases h2.2)
      rw [hpart, hdir .e1, hdir .e2, hdir .e3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hB : ∑ e ∈ E, γ e * h e.src =
        ∑ v ∈ V, h v * (γ ⟨v, .e1⟩ + γ ⟨v, .e2⟩ + γ ⟨v, .e3⟩) := by
      have hdir : ∀ d : Dir, ∑ e ∈ E.filter (fun e => e.dir = d), γ e * h e.src =
          ∑ v ∈ V, h v * γ ⟨v, d⟩ := by
        intro d
        symm
        refine Finset.sum_bij_ne_zero (fun v _ _ => ⟨v, d⟩) ?_ ?_ ?_ ?_
        · intro v _ hne
          have hgn : γ ⟨v, d⟩ ≠ 0 := fun h0 => hne (by simp [h0])
          exact Finset.mem_filter.mpr ⟨hsupp _ hgn, rfl⟩
        · intro v₁ _ _ v₂ _ _ heq
          exact congrArg PosEdge.src heq
        · intro e he hne
          obtain ⟨heE, hdir⟩ := Finset.mem_filter.mp he
          refine ⟨e.src, Finset.mem_union_left _ (Finset.mem_image_of_mem _ heE), ?_, ?_⟩
          · have heq : PosEdge.mk e.src d = e := PosEdge.ext rfl hdir.symm
            rw [heq]; intro h0; exact hne (by rw [mul_comm]; exact h0)
          · exact PosEdge.ext rfl hdir.symm
        · intro v _ _
          rw [mul_comm]
      have hpart : ∑ e ∈ E, γ e * h e.src =
          (∑ e ∈ E.filter (fun e => e.dir = .e1), γ e * h e.src) +
          (∑ e ∈ E.filter (fun e => e.dir = .e2), γ e * h e.src) +
          (∑ e ∈ E.filter (fun e => e.dir = .e3), γ e * h e.src) := by
        have hunion : E = (E.filter (fun e => e.dir = .e1) ∪ E.filter (fun e => e.dir = .e2)) ∪
            E.filter (fun e => e.dir = .e3) := by
          ext e; rcases e with ⟨v, d⟩; cases d <;> simp
        conv_lhs => rw [hunion]
        rw [Finset.sum_union, Finset.sum_union]
        · rw [Finset.disjoint_left]; intro e h1 h2; simp only [Finset.mem_filter] at h1 h2
          rw [h1.2] at h2; cases h2.2
        · rw [Finset.disjoint_left]; intro e h1 h2
          simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
          rcases h1 with h1 | h1 <;> (rw [h1.2] at h2; cases h2.2)
      rw [hpart, hdir .e1, hdir .e2, hdir .e3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hA, hB]
  rw [hident, hsum_v]

/-- Pairing a finitely supported 1-cycle `γ` against `dualRayCochain t₀` recovers the discrete
Green primitive `greenPrimitive γ M t₀`. -/
private theorem dualRayCochain_pairing_eq_greenPrimitive {γ : PosEdge → ℤ} {M : ℕ}
    {E : Finset PosEdge} (hsuppE : ∀ e, γ e ≠ 0 → e ∈ E)
    (hsuppM : ∀ e : PosEdge, γ e ≠ 0 → e.src.a < M ∧ e.tgt.a < M)
    (t₀ : TriFace) :
    ∑ e ∈ E, γ e * dualRayCochain t₀ e = greenPrimitive γ M t₀ := by
  rcases t₀ with ⟨⟨a₀, b₀⟩, o₀⟩
  have he3_eq : ∀ a b : ℤ, (PosEdge.mk ⟨a + 1, b + 1⟩ .e3).tgt = ⟨a, b⟩ := by
    intro a b; ext <;> simp [PosEdge.tgt_eq_step]
  cases o₀
  · simp only [greenPrimitive]
    rw [Finset.sum_sub_distrib]
    have hsplit : ∑ e ∈ E, γ e * dualRayCochain ⟨⟨a₀, b₀⟩, .up⟩ e =
        (∑ e ∈ E.filter (fun e => e.dir = .e3), γ e * dualRayCochain ⟨⟨a₀, b₀⟩, .up⟩ e) +
        (∑ e ∈ E.filter (fun e => e.dir = .e2), γ e * dualRayCochain ⟨⟨a₀, b₀⟩, .up⟩ e) := by
      have hpart : E = (E.filter (fun e => e.dir = .e3) ∪ E.filter (fun e => e.dir = .e2)) ∪
          E.filter (fun e => e.dir = .e1) := by ext e; rcases e with ⟨v, d⟩; cases d <;> simp
      conv_lhs => rw [hpart]
      rw [Finset.sum_union, Finset.sum_union]
      · have hzero : ∑ e ∈ E.filter (fun e => e.dir = .e1),
            γ e * dualRayCochain ⟨⟨a₀, b₀⟩, .up⟩ e = 0 :=
          Finset.sum_eq_zero fun e he => by
            have hd := (Finset.mem_filter.mp he).2
            simp [dualRayCochain, hd]
        rw [hzero, add_zero]
      · rw [Finset.disjoint_left]; intro e h1 h2; simp only [Finset.mem_filter] at h1 h2
        rw [h1.2] at h2; cases h2.2
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with h1 | h1 <;> (rw [h1.2] at h2; cases h2.2)
    rw [hsplit, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_bij_ne_zero (fun e _ _ => e.tgt.a) ?_ ?_ ?_ ?_
      · intro e he hne
        obtain ⟨_, hdir⟩ := Finset.mem_filter.mp he
        have hgn : γ e ≠ 0 := fun h0 => hne (by simp [h0])
        have hray : dualRayCochain ⟨⟨a₀, b₀⟩, .up⟩ e ≠ 0 := fun h0 => hne (by simp [h0])
        simp only [dualRayCochain, hdir] at hray
        have hcond : e.tgt.b = b₀ ∧ a₀ < e.tgt.a := by
          by_contra hc; simp [hc] at hray
        have hM := hsuppM e hgn
        simp only [Finset.mem_Icc]; omega
      · intro e₁ he₁ hne₁ e₂ he₂ hne₂ heq
        obtain ⟨_, hd₁⟩ := Finset.mem_filter.mp he₁
        obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp he₂
        have hr1 : dualRayCochain ⟨⟨a₀, b₀⟩, .up⟩ e₁ ≠ 0 := fun h0 => hne₁ (by simp [h0])
        have hr2 : dualRayCochain ⟨⟨a₀, b₀⟩, .up⟩ e₂ ≠ 0 := fun h0 => hne₂ (by simp [h0])
        simp only [dualRayCochain, hd₁] at hr1
        simp only [dualRayCochain, hd₂] at hr2
        have hc1 : e₁.tgt.b = b₀ ∧ a₀ < e₁.tgt.a := by by_contra hc; simp [hc] at hr1
        have hc2 : e₂.tgt.b = b₀ ∧ a₀ < e₂.tgt.a := by by_contra hc; simp [hc] at hr2
        rcases e₁ with ⟨⟨x₁, y₁⟩, d₁⟩; rcases e₂ with ⟨⟨x₂, y₂⟩, d₂⟩
        cases hd₁; cases hd₂
        simp only [PosEdge.tgt_eq_step,
          TriVertex.step_e3] at heq hc1 hc2
        ext <;> simp <;> omega
      · intro k hk hne
        have hka : k ≠ a₀ := fun h0 => hne (by simp [h0])
        simp only [hka, ↓reduceIte] at hne
        simp only [Finset.mem_Icc] at hk
        refine ⟨⟨⟨k + 1, b₀ + 1⟩, .e3⟩, Finset.mem_filter.mpr ⟨hsuppE _ hne, rfl⟩, ?_, ?_⟩
        · simp only [dualRayCochain, he3_eq, true_and]
          have hlt : a₀ < k := by omega
          simp [hlt, hne]
        · simp [he3_eq]
      · intro e he hne
        obtain ⟨_, hdir⟩ := Finset.mem_filter.mp he
        have hr : dualRayCochain ⟨⟨a₀, b₀⟩, .up⟩ e ≠ 0 := fun h0 => hne (by simp [h0])
        simp only [dualRayCochain, hdir] at hr ⊢
        have hc : e.tgt.b = b₀ ∧ a₀ < e.tgt.a := by by_contra hc; simp [hc] at hr
        have hne_a : e.tgt.a ≠ a₀ := by omega
        have he_eq : PosEdge.mk ⟨e.tgt.a + 1, b₀ + 1⟩ .e3 = e := by
          rcases e with ⟨⟨x, y⟩, d⟩; cases hdir
          simp only [PosEdge.tgt_eq_step,
            TriVertex.step_e3] at hc ⊢
          exact PosEdge.ext (TriVertex.ext (by dsimp; omega) (by dsimp; omega)) rfl
        simp [hc, hne_a, he_eq]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij_ne_zero (fun e _ _ => e.src.a) ?_ ?_ ?_ ?_
      · intro e he hne
        obtain ⟨_, hdir⟩ := Finset.mem_filter.mp he
        have hgn : γ e ≠ 0 := fun h0 => hne (by simp [h0])
        have hray : dualRayCochain ⟨⟨a₀, b₀⟩, .up⟩ e ≠ 0 := fun h0 => hne (by simp [h0])
        simp only [dualRayCochain, hdir] at hray
        have hcond : e.src.b = b₀ ∧ a₀ < e.src.a := by
          by_contra hc; simp [hc] at hray
        have hM := hsuppM e hgn
        simp only [Finset.mem_Icc]; omega
      · intro e₁ he₁ hne₁ e₂ he₂ hne₂ heq
        obtain ⟨_, hd₁⟩ := Finset.mem_filter.mp he₁
        obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp he₂
        have hr1 : dualRayCochain ⟨⟨a₀, b₀⟩, .up⟩ e₁ ≠ 0 := fun h0 => hne₁ (by simp [h0])
        have hr2 : dualRayCochain ⟨⟨a₀, b₀⟩, .up⟩ e₂ ≠ 0 := fun h0 => hne₂ (by simp [h0])
        simp only [dualRayCochain, hd₁] at hr1
        simp only [dualRayCochain, hd₂] at hr2
        have hc1 : e₁.src.b = b₀ ∧ a₀ < e₁.src.a := by by_contra hc; simp [hc] at hr1
        have hc2 : e₂.src.b = b₀ ∧ a₀ < e₂.src.a := by by_contra hc; simp [hc] at hr2
        rcases e₁ with ⟨⟨x₁, y₁⟩, d₁⟩; rcases e₂ with ⟨⟨x₂, y₂⟩, d₂⟩
        cases hd₁; cases hd₂
        dsimp only at heq hc1 hc2
        ext <;> simp <;> omega
      · intro k hk hne
        have hka : k ≠ a₀ := fun h0 => hne (by simp [h0])
        simp only [hka, ↓reduceIte, neg_ne_zero] at hne
        simp only [Finset.mem_Icc] at hk
        refine ⟨⟨⟨k, b₀⟩, .e2⟩, Finset.mem_filter.mpr ⟨hsuppE _ hne, rfl⟩, ?_, rfl⟩
        simp only [dualRayCochain, true_and]
        have hlt : a₀ < k := by omega
        simp [hlt, hne]
      · intro e he hne
        obtain ⟨_, hdir⟩ := Finset.mem_filter.mp he
        have hr : dualRayCochain ⟨⟨a₀, b₀⟩, .up⟩ e ≠ 0 := fun h0 => hne (by simp [h0])
        simp only [dualRayCochain, hdir] at hr ⊢
        have hc : e.src.b = b₀ ∧ a₀ < e.src.a := by by_contra hc; simp [hc] at hr
        have hne_a : e.src.a ≠ a₀ := by omega
        have he_eq : PosEdge.mk ⟨e.src.a, b₀⟩ .e2 = e := by
          rcases e with ⟨⟨x, y⟩, d⟩; cases hdir; exact PosEdge.ext (TriVertex.ext rfl hc.1.symm) rfl
        simp [hc, hne_a, he_eq]
  · simp only [greenPrimitive]
    rw [Finset.sum_sub_distrib]
    have hsplit : ∑ e ∈ E, γ e * dualRayCochain ⟨⟨a₀, b₀⟩, .down⟩ e =
        (∑ e ∈ E.filter (fun e => e.dir = .e3), γ e * dualRayCochain ⟨⟨a₀, b₀⟩, .down⟩ e) +
        (∑ e ∈ E.filter (fun e => e.dir = .e2), γ e * dualRayCochain ⟨⟨a₀, b₀⟩, .down⟩ e) := by
      have hpart : E = (E.filter (fun e => e.dir = .e3) ∪ E.filter (fun e => e.dir = .e2)) ∪
          E.filter (fun e => e.dir = .e1) := by ext e; rcases e with ⟨v, d⟩; cases d <;> simp
      conv_lhs => rw [hpart]
      rw [Finset.sum_union, Finset.sum_union]
      · have hzero : ∑ e ∈ E.filter (fun e => e.dir = .e1),
            γ e * dualRayCochain ⟨⟨a₀, b₀⟩, .down⟩ e = 0 :=
          Finset.sum_eq_zero fun e he => by
            have hd := (Finset.mem_filter.mp he).2
            simp [dualRayCochain, hd]
        rw [hzero, add_zero]
      · rw [Finset.disjoint_left]; intro e h1 h2; simp only [Finset.mem_filter] at h1 h2
        rw [h1.2] at h2; cases h2.2
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with h1 | h1 <;> (rw [h1.2] at h2; cases h2.2)
    rw [hsplit, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_bij_ne_zero (fun e _ _ => e.tgt.a) ?_ ?_ ?_ ?_
      · intro e he hne
        obtain ⟨_, hdir⟩ := Finset.mem_filter.mp he
        have hgn : γ e ≠ 0 := fun h0 => hne (by simp [h0])
        have hray : dualRayCochain ⟨⟨a₀, b₀⟩, .down⟩ e ≠ 0 := fun h0 => hne (by simp [h0])
        simp only [dualRayCochain, hdir] at hray
        have hcond : e.tgt.b = b₀ ∧ a₀ ≤ e.tgt.a := by
          by_contra hc; simp [hc] at hray
        have hM := hsuppM e hgn
        simp only [Finset.mem_Icc]; omega
      · intro e₁ he₁ hne₁ e₂ he₂ hne₂ heq
        obtain ⟨_, hd₁⟩ := Finset.mem_filter.mp he₁
        obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp he₂
        have hr1 : dualRayCochain ⟨⟨a₀, b₀⟩, .down⟩ e₁ ≠ 0 := fun h0 => hne₁ (by simp [h0])
        have hr2 : dualRayCochain ⟨⟨a₀, b₀⟩, .down⟩ e₂ ≠ 0 := fun h0 => hne₂ (by simp [h0])
        simp only [dualRayCochain, hd₁] at hr1
        simp only [dualRayCochain, hd₂] at hr2
        have hc1 : e₁.tgt.b = b₀ ∧ a₀ ≤ e₁.tgt.a := by by_contra hc; simp [hc] at hr1
        have hc2 : e₂.tgt.b = b₀ ∧ a₀ ≤ e₂.tgt.a := by by_contra hc; simp [hc] at hr2
        rcases e₁ with ⟨⟨x₁, y₁⟩, d₁⟩; rcases e₂ with ⟨⟨x₂, y₂⟩, d₂⟩
        cases hd₁; cases hd₂
        simp only [PosEdge.tgt_eq_step,
          TriVertex.step_e3] at heq hc1 hc2
        ext <;> simp <;> omega
      · intro k hk hne
        simp only [Finset.mem_Icc] at hk
        refine ⟨⟨⟨k + 1, b₀ + 1⟩, .e3⟩, Finset.mem_filter.mpr ⟨hsuppE _ hne, rfl⟩, ?_, ?_⟩
        · simp [dualRayCochain, he3_eq, hk.1, hne]
        · simp [he3_eq]
      · intro e he hne
        obtain ⟨_, hdir⟩ := Finset.mem_filter.mp he
        have hr : dualRayCochain ⟨⟨a₀, b₀⟩, .down⟩ e ≠ 0 := fun h0 => hne (by simp [h0])
        simp only [dualRayCochain, hdir] at hr ⊢
        have hc : e.tgt.b = b₀ ∧ a₀ ≤ e.tgt.a := by by_contra hc; simp [hc] at hr
        have he_eq : PosEdge.mk ⟨e.tgt.a + 1, b₀ + 1⟩ .e3 = e := by
          rcases e with ⟨⟨x, y⟩, d⟩; cases hdir
          simp only [PosEdge.tgt_eq_step,
            TriVertex.step_e3] at hc ⊢
          exact PosEdge.ext (TriVertex.ext (by dsimp; omega) (by dsimp; omega)) rfl
        simp [hc, he_eq]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij_ne_zero (fun e _ _ => e.src.a) ?_ ?_ ?_ ?_
      · intro e he hne
        obtain ⟨_, hdir⟩ := Finset.mem_filter.mp he
        have hgn : γ e ≠ 0 := fun h0 => hne (by simp [h0])
        have hray : dualRayCochain ⟨⟨a₀, b₀⟩, .down⟩ e ≠ 0 := fun h0 => hne (by simp [h0])
        simp only [dualRayCochain, hdir] at hray
        have hcond : e.src.b = b₀ ∧ a₀ < e.src.a := by
          by_contra hc; simp [hc] at hray
        have hM := hsuppM e hgn
        simp only [Finset.mem_Icc]; omega
      · intro e₁ he₁ hne₁ e₂ he₂ hne₂ heq
        obtain ⟨_, hd₁⟩ := Finset.mem_filter.mp he₁
        obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp he₂
        have hr1 : dualRayCochain ⟨⟨a₀, b₀⟩, .down⟩ e₁ ≠ 0 := fun h0 => hne₁ (by simp [h0])
        have hr2 : dualRayCochain ⟨⟨a₀, b₀⟩, .down⟩ e₂ ≠ 0 := fun h0 => hne₂ (by simp [h0])
        simp only [dualRayCochain, hd₁] at hr1
        simp only [dualRayCochain, hd₂] at hr2
        have hc1 : e₁.src.b = b₀ ∧ a₀ < e₁.src.a := by by_contra hc; simp [hc] at hr1
        have hc2 : e₂.src.b = b₀ ∧ a₀ < e₂.src.a := by by_contra hc; simp [hc] at hr2
        rcases e₁ with ⟨⟨x₁, y₁⟩, d₁⟩; rcases e₂ with ⟨⟨x₂, y₂⟩, d₂⟩
        cases hd₁; cases hd₂
        dsimp only at heq hc1 hc2
        ext <;> simp <;> omega
      · intro k hk hne
        have hka : k ≠ a₀ := fun h0 => hne (by simp [h0])
        simp only [hka, ↓reduceIte, neg_ne_zero] at hne
        simp only [Finset.mem_Icc] at hk
        refine ⟨⟨⟨k, b₀⟩, .e2⟩, Finset.mem_filter.mpr ⟨hsuppE _ hne, rfl⟩, ?_, rfl⟩
        simp only [dualRayCochain, true_and]
        have hlt : a₀ < k := by omega
        simp [hlt, hne]
      · intro e he hne
        obtain ⟨_, hdir⟩ := Finset.mem_filter.mp he
        have hr : dualRayCochain ⟨⟨a₀, b₀⟩, .down⟩ e ≠ 0 := fun h0 => hne (by simp [h0])
        simp only [dualRayCochain, hdir] at hr ⊢
        have hc : e.src.b = b₀ ∧ a₀ < e.src.a := by by_contra hc; simp [hc] at hr
        have hne_a : e.src.a ≠ a₀ := by omega
        have he_eq : PosEdge.mk ⟨e.src.a, b₀⟩ .e2 = e := by
          rcases e with ⟨⟨x, y⟩, d⟩; cases hdir; exact PosEdge.ext (TriVertex.ext rfl hc.1.symm) rfl
        simp [hc, hne_a, he_eq]

/-- Every finite simply connected region `R` has a **connected boundary graph**: any two
boundary vertices are connected by a walk in `∂R`. -/
theorem boundary_connected_of_isSimplyConnected {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) :
    ∀ u ∈ R.boundaryVertices, ∀ v ∈ R.boundaryVertices, Nonempty (BoundaryWalk R u v) := by
  classical
  let Tfin : Finset TriFace := hfin.toFinset
  let Bfin : Finset PosEdge := (R.boundaryEdges_finite_of_isFinite hfin).toFinset
  have hTmem : ∀ t, t ∈ Tfin ↔ t ∈ R.triangles := fun t => Set.Finite.mem_toFinset hfin
  have hBmem : ∀ e, e ∈ Bfin ↔ e ∈ R.boundaryEdges :=
    fun e => Set.Finite.mem_toFinset (R.boundaryEdges_finite_of_isFinite hfin)
  intro u₀ hu₀ v₀ hv₀
  let Comp : Set TriVertex := {w | Nonempty (BoundaryWalk R u₀ w)}
  by_contra hnot
  let indR : TriFace → ℤ := fun t => if t ∈ Tfin then 1 else 0
  let γR : PosEdge → ℤ := boundary2 indR
  let γ₁ : PosEdge → ℤ := fun e => if e.src ∈ Comp then γR e else 0
  let γ₂ : PosEdge → ℤ := fun e => if e.src ∈ Comp then 0 else γR e
  have hγR_supp : ∀ e, γR e ≠ 0 → e ∈ R.boundaryEdges := by
    intro e hne
    simp only [γR, boundary2, indR, hTmem] at hne
    by_cases hu : e.upTriangle ∈ R.triangles <;> by_cases hd : e.downTriangle ∈ R.triangles
    · simp [hu, hd] at hne
    · exact ⟨Or.inl hu, fun h => hd h.2⟩
    · exact ⟨Or.inr hd, fun h => hu h.1⟩
    · simp [hu, hd] at hne
  have hγR_nz : ∀ e ∈ R.boundaryEdges, γR e ≠ 0 := by
    intro e ⟨he, hni⟩
    simp only [γR, boundary2, indR, hTmem]
    rcases he with hu | hd
    · have hnd : e.downTriangle ∉ R.triangles := fun hd => hni ⟨hu, hd⟩
      simp [hu, hnd]
    · have hnu : e.upTriangle ∉ R.triangles := fun hu => hni ⟨hu, hd⟩
      simp [hnu, hd]
  have hComp_edge : ∀ e ∈ R.boundaryEdges, (e.src ∈ Comp ↔ e.tgt ∈ Comp) := by
    intro e he
    have happend : ∀ {a b c : TriVertex}, BoundaryWalk R a b → BoundaryWalk R b c →
        BoundaryWalk R a c := by
      intro a b c p q
      induction p with
      | nil _ => exact q
      | fwd e' he' h1 h2 p ih => exact .fwd e' he' h1 h2 (ih q)
      | bwd e' he' h1 h2 p ih => exact .bwd e' he' h1 h2 (ih q)
    constructor
    · rintro ⟨p⟩; exact ⟨happend p (.fwd e he rfl rfl (.nil _))⟩
    · rintro ⟨p⟩; exact ⟨happend p (.bwd e he rfl rfl (.nil _))⟩
  have hcyc1 : ∀ w, boundary1 γ₁ w = 0 := by
    intro w
    have htot : boundary1 γR w = 0 := boundary1_boundary2 indR w
    by_cases hw : w ∈ Comp
    · have hmatch : boundary1 γ₁ w = boundary1 γR w := by
        have hstep : ∀ d : Dir, γ₁ ⟨w.stepBack d, d⟩ = γR ⟨w.stepBack d, d⟩ := by
          intro d
          by_cases h0 : γR ⟨w.stepBack d, d⟩ = 0
          · simp [γ₁, h0]
          · have hb := hγR_supp _ h0
            have htgt : (PosEdge.mk (w.stepBack d) d).tgt = w := TriVertex.step_stepBack w d
            have hsrc : w.stepBack d ∈ Comp := (hComp_edge _ hb).mpr (by rwa [htgt])
            simp [γ₁, hsrc]
        simp only [boundary1]
        rw [hstep .e1, hstep .e2, hstep .e3]
        simp only [γ₁, hw, ↓reduceIte]
      rw [hmatch, htot]
    · have hzero : ∀ d : Dir, γ₁ ⟨w.stepBack d, d⟩ = 0 := by
        intro d
        by_cases h0 : γR ⟨w.stepBack d, d⟩ = 0
        · simp [γ₁, h0]
        · have hb := hγR_supp _ h0
          have htgt : (PosEdge.mk (w.stepBack d) d).tgt = w := TriVertex.step_stepBack w d
          have hnsrc : w.stepBack d ∉ Comp := fun hs => hw (htgt ▸ (hComp_edge _ hb).mp hs)
          simp [γ₁, hnsrc]
      simp only [boundary1]
      rw [hzero .e1, hzero .e2, hzero .e3]
      simp only [γ₁, hw, ↓reduceIte]
      omega
  have hcyc2 : ∀ w, boundary1 γ₂ w = 0 := by
    intro w
    have h1 := hcyc1 w
    have htot : boundary1 γR w = 0 := boundary1_boundary2 indR w
    have hadd : ∀ e, γ₁ e + γ₂ e = γR e := fun e => by
      simp only [γ₁, γ₂]; split_ifs <;> omega
    simp only [boundary1] at h1 htot ⊢
    have h1' := hadd ⟨w.stepBack .e1, .e1⟩
    have h2' := hadd ⟨w.stepBack .e2, .e2⟩
    have h3' := hadd ⟨w.stepBack .e3, .e3⟩
    have h4' := hadd ⟨w, .e1⟩
    have h5' := hadd ⟨w, .e2⟩
    have h6' := hadd ⟨w, .e3⟩
    omega
  let M : ℕ := (Bfin.sup (fun e => max e.src.a.natAbs e.tgt.a.natAbs)) +
    (Tfin.sup (fun t => t.base.a.natAbs)) + 2
  have hsuppR_M : ∀ e : PosEdge, γR e ≠ 0 → e.src.a < M ∧ e.tgt.a < M := by
    intro e hne
    have heB : e ∈ Bfin := (hBmem e).mpr (hγR_supp e hne)
    have hle := Finset.le_sup (f := fun e : PosEdge => max e.src.a.natAbs e.tgt.a.natAbs) heB
    have : max e.src.a.natAbs e.tgt.a.natAbs ≤ Bfin.sup
        (fun e : PosEdge => max e.src.a.natAbs e.tgt.a.natAbs) := hle
    omega
  have hsupp1_M : ∀ e : PosEdge, γ₁ e ≠ 0 → e.src.a < M ∧ e.tgt.a < M :=
    fun e hne => hsuppR_M e (fun h0 => hne (by simp [γ₁, h0]))
  have hsupp2_M : ∀ e : PosEdge, γ₂ e ≠ 0 → e.src.a < M ∧ e.tgt.a < M :=
    fun e hne => hsuppR_M e (fun h0 => hne (by simp [γ₂, h0]))
  have hsupp1_B : ∀ e, γ₁ e ≠ 0 → e ∈ Bfin :=
    fun e hne => (hBmem e).mpr (hγR_supp e (fun h0 => hne (by simp [γ₁, h0])))
  let f₁ : TriFace → ℤ := fun t => -greenPrimitive γ₁ M t
  let f₂ : TriFace → ℤ := fun t => -greenPrimitive γ₂ M t
  have hbd1 : ∀ e, boundary2 f₁ e = γ₁ e := discrete_green_boundary hcyc1 hsupp1_M
  have hbd2 : ∀ e, boundary2 f₂ e = γ₂ e := discrete_green_boundary hcyc2 hsupp2_M
  have hsum_f : ∀ t, f₁ t + f₂ t = indR t := by
    refine eq_of_boundary2_eq (M := M) ?_ ?_ ?_
    · intro t ht
      simp only [f₁, f₂, greenPrimitive_zero_right ht, neg_zero, add_zero]
    · intro t ht
      have hnt : t ∉ Tfin := by
        intro hmem
        have hle := Finset.le_sup (f := fun t : TriFace => t.base.a.natAbs) hmem
        omega
      simp [indR, hnt]
    · intro e
      have hadd : γ₁ e + γ₂ e = γR e := by simp only [γ₁, γ₂]; split_ifs <;> omega
      have hlin : boundary2 (fun t => f₁ t + f₂ t) e = boundary2 f₁ e + boundary2 f₂ e := by
        simp only [boundary2]; omega
      rw [hlin, hbd1, hbd2, hadd]
  have hf1_out : ∀ t, t ∉ R.triangles → f₁ t = 0 := by
    intro t ht
    have hpair := dualRayCochain_pairing_eq_greenPrimitive hsupp1_B hsupp1_M t
    have hzero := cycle_pairing_eq_zero hR (dualRayCochain_closed_off ht)
      (fun e he => R.boundaryEdges_subset_edges ((hBmem e).mp he)) hsupp1_B hcyc1
    simp only [f₁]
    omega
  have hA_ne : ∃ t ∈ R.triangles, f₁ t ≠ 0 := by
    obtain ⟨e, he, hu_ep⟩ := hu₀
    have hsrc_in : e.src ∈ Comp := by
      rcases hu_ep with rfl | rfl
      · exact ⟨.nil _⟩
      · exact (hComp_edge e he).mpr ⟨.nil _⟩
    have hγ1_nz : γ₁ e ≠ 0 := by
      simp only [γ₁, hsrc_in, ↓reduceIte]
      exact hγR_nz e he
    rw [← hbd1 e] at hγ1_nz
    simp only [boundary2] at hγ1_nz
    by_cases hu : e.upTriangle ∈ R.triangles
    · by_cases h0 : f₁ e.upTriangle = 0
      · exfalso
        have hnd : e.downTriangle ∉ R.triangles := fun hd => he.2 ⟨hu, hd⟩
        rw [h0, hf1_out _ hnd] at hγ1_nz
        exact hγ1_nz rfl
      · exact ⟨e.upTriangle, hu, h0⟩
    · have hd : e.downTriangle ∈ R.triangles := he.1.resolve_left hu
      rw [hf1_out _ hu] at hγ1_nz
      exact ⟨e.downTriangle, hd, by omega⟩
  have hB_ne : ∃ t ∈ R.triangles, f₁ t = 0 := by
    obtain ⟨e, he, hv_ep⟩ := hv₀
    have hsrc_out : e.src ∉ Comp := by
      rcases hv_ep with rfl | rfl
      · exact hnot
      · intro hs; exact hnot ((hComp_edge e he).mp hs)
    have hγ1_z : γ₁ e = 0 := by simp [γ₁, hsrc_out]
    rw [← hbd1 e] at hγ1_z
    simp only [boundary2] at hγ1_z
    rcases he.1 with hu | hd
    · have hnd : e.downTriangle ∉ R.triangles := fun hd => he.2 ⟨hu, hd⟩
      rw [hf1_out _ hnd] at hγ1_z
      exact ⟨e.upTriangle, hu, by omega⟩
    · have hnu : e.upTriangle ∉ R.triangles := fun hu => he.2 ⟨hu, hd⟩
      rw [hf1_out _ hnu] at hγ1_z
      exact ⟨e.downTriangle, hd, by omega⟩
  have hvertex_const : ∀ {w : TriVertex} {t₁ t₂ : TriFace},
      t₁ ∈ R.triangles → t₂ ∈ R.triangles → w ∈ t₁.vertices → w ∈ t₂.vertices →
      (f₁ t₁ ≠ 0 ↔ f₁ t₂ ≠ 0) := by
    intro w t₁ t₂ ht₁ ht₂ hw₁ hw₂
    have hnot_both : ∀ (tA tB : TriFace), tA ∈ R.triangles → tB ∈ R.triangles →
        w ∈ tA.vertices → w ∈ tB.vertices → f₁ tA ≠ 0 → f₁ tB = 0 → False := by
      intro tA tB htA htB hwA hwB hA hB
      have h_w_in_Comp : ∀ e : PosEdge, (w = e.src ∨ w = e.tgt) →
          f₁ e.upTriangle ≠ f₁ e.downTriangle → w ∈ Comp := by
        intro e hw_ep hne
        have hγ1 : γ₁ e ≠ 0 := by rw [← hbd1 e]; simp only [boundary2]; omega
        have hb := hγR_supp e (fun h0 => hγ1 (by simp [γ₁, h0]))
        have hsrc : e.src ∈ Comp := by by_contra hc; simp [γ₁, hc] at hγ1
        rcases hw_ep with rfl | rfl
        · exact hsrc
        · exact (hComp_edge e hb).mp hsrc
      have h_w_not_Comp : ∀ e : PosEdge, (w = e.src ∨ w = e.tgt) →
          f₂ e.upTriangle ≠ f₂ e.downTriangle → w ∉ Comp := by
        intro e hw_ep hne
        have hγ2 : γ₂ e ≠ 0 := by rw [← hbd2 e]; simp only [boundary2]; omega
        have hb := hγR_supp e (fun h0 => hγ2 (by simp [γ₂, h0]))
        have hnsrc : e.src ∉ Comp := by intro hc; simp [γ₂, hc] at hγ2
        rcases hw_ep with rfl | rfl
        · exact hnsrc
        · intro ht; exact hnsrc ((hComp_edge e hb).mpr ht)
      rcases w with ⟨wa, wb⟩
      have hfan6 : ∀ t : TriFace, TriVertex.mk wa wb ∈ t.vertices →
          t = ⟨⟨wa, wb⟩, .up⟩ ∨ t = ⟨⟨wa, wb⟩, .down⟩ ∨ t = ⟨⟨wa - 1, wb⟩, .up⟩ ∨
          t = ⟨⟨wa - 1, wb - 1⟩, .down⟩ ∨ t = ⟨⟨wa - 1, wb - 1⟩, .up⟩ ∨
          t = ⟨⟨wa, wb - 1⟩, .down⟩ := by
        rintro ⟨⟨ta, tb⟩, o⟩ hw
        cases o <;>
          simp only [TriFace.vertices_up, TriFace.vertices_down, TriVertex.step_e1,
            TriVertex.step_e2, Finset.mem_insert, Finset.mem_singleton,
              TriFace.mk.injEq, TriVertex.mk.injEq, reduceCtorEq, and_false, and_true, or_false,
                false_or] at hw ⊢ <;>
          rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hstep_eq : ∀ (g : TriFace → ℤ),
          (∀ e : PosEdge, (TriVertex.mk wa wb = e.src ∨ TriVertex.mk wa wb = e.tgt) →
            g e.upTriangle = g e.downTriangle) →
          g ⟨⟨wa, wb⟩, .up⟩ = g ⟨⟨wa, wb⟩, .down⟩ ∧
          g ⟨⟨wa, wb⟩, .down⟩ = g ⟨⟨wa - 1, wb⟩, .up⟩ ∧
          g ⟨⟨wa - 1, wb⟩, .up⟩ = g ⟨⟨wa - 1, wb - 1⟩, .down⟩ ∧
          g ⟨⟨wa - 1, wb - 1⟩, .down⟩ = g ⟨⟨wa - 1, wb - 1⟩, .up⟩ ∧
          g ⟨⟨wa - 1, wb - 1⟩, .up⟩ = g ⟨⟨wa, wb - 1⟩, .down⟩ := by
        intro g hg
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have := hg ⟨⟨wa + 1, wb + 1⟩, .e3⟩ (Or.inr (by simp [PosEdge.tgt_eq_step]))
          simpa [PosEdge.tgt_eq_step] using this
        · have := hg ⟨⟨wa, wb⟩, .e2⟩ (Or.inl rfl)
          simpa using this.symm
        · have := hg ⟨⟨wa - 1, wb⟩, .e1⟩ (Or.inr (by simp [PosEdge.tgt_eq_step]))
          simpa using this
        · have := hg ⟨⟨wa, wb⟩, .e3⟩ (Or.inl rfl)
          simpa [PosEdge.tgt_eq_step] using this.symm
        · have := hg ⟨⟨wa, wb - 1⟩, .e2⟩ (Or.inr (by simp [PosEdge.tgt_eq_step]))
          simpa using this
      by_cases hwC : TriVertex.mk wa wb ∈ Comp
      · have hconst := hstep_eq f₂ (fun e hw_ep => by
          by_contra hne; exact h_w_not_Comp e hw_ep hne hwC)
        have hAB : f₂ tA = f₂ tB := by
          rcases hfan6 tA hwA with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hfan6 tB hwB with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hsumA := hsum_f tA
        have hsumB := hsum_f tB
        simp only [indR, hTmem, htA, htB, ↓reduceIte] at hsumA hsumB
        omega
      · have hconst := hstep_eq f₁ (fun e hw_ep => by
          by_contra hne; exact hwC (h_w_in_Comp e hw_ep hne))
        have hAB : f₁ tA = f₁ tB := by
          rcases hfan6 tA hwA with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hfan6 tB hwB with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        omega
    exact ⟨fun h1 => by by_contra h2; exact hnot_both t₁ t₂ ht₁ ht₂ hw₁ hw₂ h1 h2,
           fun h2 => by by_contra h1; exact hnot_both t₂ t₁ ht₂ ht₁ hw₂ hw₁ h2 h1⟩
  have hbase_mem : ∀ t : TriFace, t.base ∈ t.vertices := fun ⟨_, o⟩ => by
    cases o <;> simp [TriFace.vertices_up, TriFace.vertices_down]
  obtain ⟨tA, htA, hfA⟩ := hA_ne
  obtain ⟨tB, htB, hfB⟩ := hB_ne
  have hvA : tA.base ∈ R.vertices := ⟨tA, htA, hbase_mem tA⟩
  have hvB : tB.base ∈ R.vertices := ⟨tB, htB, hbase_mem tB⟩
  obtain ⟨p⟩ := hR.connected tA.base hvA tB.base hvB
  have hprop : ∀ {x y : TriVertex} (q : GridWalk R x y),
      (∃ t ∈ R.triangles, x ∈ t.vertices ∧ f₁ t ≠ 0) →
      (∃ t ∈ R.triangles, y ∈ t.vertices ∧ f₁ t ≠ 0) := by
    intro x y q
    induction q with
    | nil _ => exact id
    | cons s q ih =>
      intro ⟨t, ht, hx, hft⟩
      apply ih
      cases s with
      | fwd e he h1 h2 =>
        subst h1; subst h2
        rcases he with hu | hd
        · refine ⟨e.upTriangle, hu, by simp [TriFace.upTriangle_vertices], ?_⟩
          exact (hvertex_const ht hu hx (by simp [TriFace.upTriangle_vertices])).mp hft
        · refine ⟨e.downTriangle, hd, by simp [TriFace.downTriangle_vertices], ?_⟩
          exact (hvertex_const ht hd hx (by simp [TriFace.downTriangle_vertices])).mp hft
      | bwd e he h1 h2 =>
        subst h1; subst h2
        rcases he with hu | hd
        · refine ⟨e.upTriangle, hu, by simp [TriFace.upTriangle_vertices], ?_⟩
          exact (hvertex_const ht hu hx (by simp [TriFace.upTriangle_vertices])).mp hft
        · refine ⟨e.downTriangle, hd, by simp [TriFace.downTriangle_vertices], ?_⟩
          exact (hvertex_const ht hd hx (by simp [TriFace.downTriangle_vertices])).mp hft
  obtain ⟨t', ht', hv', hft'⟩ :=
    hprop p ⟨tA, htA, hbase_mem tA, hfA⟩
  have := (hvertex_const ht' htB hv' (hbase_mem tB)).mp hft'
  exact this hfB

end Papers.arxiv_2603_02476
