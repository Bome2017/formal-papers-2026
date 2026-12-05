module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dudenhefner, "Mechanized
   Undecidability of Higher-order beta-Matching (Extended Version)", arXiv:2602.02091,
   https://arxiv.org/abs/2602.02091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02091.IntersectionBase
import Papers.arxiv_2602_02091.SemanticGadgets
import Papers.arxiv_2602_02091.TermCoding

/-!
# Uniform Intersection Type Construction and Semantic Soundness (`prop:uniform` (3))

This module defines the uniform intersection type $T_\mathfrak{R}$ (`uniformITy R`) encoding
Problem $\mathbf{0}^+ \Rightarrow^* \mathbf{1}^+$ and proves semantic soundness for normal
inhabitants of the inner rewriting and expansion judgments.

## Main definitions

* `Papers.arxiv_2602_02091.uniformITy`: intersection type $T_\mathfrak{R}$ (`prop:uniform` (3)).
* `Papers.arxiv_2602_02091.iGammaCtx`, `iGammaWithY`: intersection contexts for the reduction.

## Main results

* `Papers.arxiv_2602_02091.ityping_q_sound`, `ityping_r_sound`: semantic soundness for
  normal-form inhabitants of the word-rewriting and word-expansion judgments.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

/-! ### Uniform Intersection Type `T_R` (`prop:uniform` (3)) -/

/-- Position atom `•`. -/
@[expose] def atomPosBullet : ITy := .atom 0

/-- Position atom `0`. -/
@[expose] def atomPos0 : ITy := .atom 1

/-- Position atom `1`. -/
@[expose] def atomPos1 : ITy := .atom 2

/-- Goal wrapper atom disjoint from all position and symbol atoms. -/
@[expose] def atomGoal : ITy := .atom 3

/-- Symbol atom encoding symbol `a : ℕ` (disjoint from position and goal atoms). -/
@[expose] def atomSym (a : ℕ) : ITy := .atom (a + 4)

/-- End-marker symbol atom `$` for alphabet `{0, ..., K}`. -/
@[expose] def atomDollar (K : ℕ) : ITy := atomSym (K + 1)

/-- Single-assumption intersection arrow `[a] → b`. -/
@[expose] def iArr1 (a b : ITy) : ITy := ITy.arrow [a] b

/-- Binary single-assumption intersection arrow `[a] → [b] → c`. -/
@[expose] def iArr2 (a b c : ITy) : ITy := ITy.arrow [a] (ITy.arrow [b] c)

/-- Position atom assigned to `p_j` at index `t` (`•` unless `t = j+1` (`1`) or `t = j+2` (`0`)). -/
@[expose] def posAtom (j t : ℕ) : ITy :=
  if t = j + 1 then atomPos1 else if t = j + 2 then atomPos0 else atomPosBullet

/-- Intersection type list for rule variable `r_k` (`xmp:inh_Q`). -/
@[expose] def ityR (K : ℕ) (r : SSTSRule) : List ITy :=
  [iArr2 atomPos1 (atomSym r.c) (atomSym r.a),
   iArr2 atomPos0 (atomSym r.d) (atomSym r.b)] ++
    (List.range (K + 1)).map fun s ↦ iArr2 atomPosBullet (atomSym s) (atomSym s)

/-- Intersection type list for `z_0` (`xmp:inh_R`). -/
@[expose] def ityZ0 (K : ℕ) : List ITy :=
  [iArr2 atomPosBullet (atomSym 0) (atomSym 0),
   iArr2 atomPosBullet (atomSym 1) (atomDollar K),
   iArr2 atomPos0 (atomSym 0) (atomSym 1),
   iArr2 atomPos1 (atomSym 0) (atomSym 0)]

/-- Intersection type list for `z_1` (`xmp:inh_Q`). -/
@[expose] def ityZ1 : List ITy := [atomSym 1]

/-- Intersection type list for `z_*` (`xmp:inh_R`). -/
@[expose] def ityZStar (K : ℕ) : List ITy :=
  [iArr2 atomPosBullet (iArr1 atomPosBullet (atomSym 0)) (atomSym 0),
   ITy.arrow [atomPosBullet]
     (ITy.arrow [iArr1 atomPosBullet (atomDollar K), iArr1 atomPos0 (atomSym 1)] (atomDollar K)),
   iArr2 atomPos0 (iArr1 atomPos1 (atomSym 0)) (atomSym 1),
   iArr2 atomPos1 (iArr1 atomPosBullet (atomSym 0)) (atomSym 0)]

/-- Outer intersection argument list `[ityR K r₁, ..., ityR K r_L, ityZ0 K, ityZ1, ityZStar K]`. -/
@[expose] def ityBaseDom (R : SSTS) : List (List ITy) :=
  R.map (ityR (maxSymbol R)) ++ [ityZ0 (maxSymbol R), ityZ1, ityZStar (maxSymbol R)]

/-- One branch `Γ_base → [pos] → res` of `uniformITy R`. -/
@[expose] def ityBranch (R : SSTS) (pos res : ITy) : ITy :=
  iArrList (ityBaseDom R) (iArr1 pos res)

/-- The intersection type `T_R` (`prop:uniform` (3)) encoding `SSTS01 R`:
`(([φ_•, φ_1, φ_0] → goal) → goal)`. -/
@[expose] def uniformITy (R : SSTS) : ITy :=
  let K := maxSymbol R
  iArr1 (ITy.arrow [ityBranch R atomPosBullet (atomDollar K),
    ityBranch R atomPos1 (atomSym 0),
    ityBranch R atomPos0 (atomSym 1)] atomGoal) atomGoal

/-! ### Intersection Contexts for Soundness & Completeness -/

/-- Base intersection context binding rule variables `r_k` and `z_0, z_1, z_*` for `R`. -/
@[expose] def iGammaBase (R : SSTS) : ICtx :=
  ((List.range R.length).map fun k ↦ (varR k, ityR (maxSymbol R) (R.getD k ⟨0, 0, 0, 0⟩))) ++
    [(varZ0, ityZ0 (maxSymbol R)), (varZ1, ityZ1), (varZStar, ityZStar (maxSymbol R))]

/-- Intersection context `Γ_m^t` with `p_0, ..., p_{m-1}` typed at index `t`. -/
@[expose] def iGammaCtx (R : SSTS) : ℕ → ℕ → ICtx
  | 0, _ => iGammaBase R
  | m + 1, t => (varP m, [posAtom m t]) :: iGammaCtx R m t

/-- Intersection context `Γ_m^t` extended with the outer continuation variable `y` (`varU`). -/
@[expose] def iGammaWithY (R : SSTS) (m t : ℕ) : ICtx :=
  iGammaCtx R m t ++
    [(varU, [ITy.arrow [ityBranch R atomPosBullet (atomDollar (maxSymbol R)),
      ityBranch R atomPos1 (atomSym 0),
      ityBranch R atomPos0 (atomSym 1)] atomGoal])]

theorem atomSym_eq (a : ℕ) : atomSym a = .atom (a + 4) := rfl

theorem atomDollar_eq (K : ℕ) : atomDollar K = atomSym (K + 1) := rfl

theorem atomGoal_eq : atomGoal = .atom 3 := rfl

theorem iArr1_eq (a b : ITy) : iArr1 a b = ITy.arrow [a] b := rfl

theorem iArr2_eq (a b c : ITy) : iArr2 a b c = ITy.arrow [a] (ITy.arrow [b] c) := rfl

theorem posAtom_zero (j : ℕ) : posAtom j 0 = atomPosBullet := by simp [posAtom]

theorem posAtom_hit_one {j t : ℕ} (h : t = j + 1) : posAtom j t = atomPos1 := by
  simp [posAtom, h]

theorem posAtom_hit_zero {j t : ℕ} (h : t = j + 2) : posAtom j t = atomPos0 := by
  simp [posAtom, h]

theorem posAtom_bullet {j t : ℕ} (h1 : t ≠ j + 1) (h2 : t ≠ j + 2) :
    posAtom j t = atomPosBullet := by
  simp [posAtom, h1, h2]

theorem ityZ0_eq (K : ℕ) :
    ityZ0 K = [iArr2 atomPosBullet (atomSym 0) (atomSym 0),
      iArr2 atomPosBullet (atomSym 1) (atomDollar K),
      iArr2 atomPos0 (atomSym 0) (atomSym 1),
      iArr2 atomPos1 (atomSym 0) (atomSym 0)] := rfl

theorem ityZStar_eq (K : ℕ) :
    ityZStar K = [iArr2 atomPosBullet (iArr1 atomPosBullet (atomSym 0)) (atomSym 0),
      ITy.arrow [atomPosBullet]
        (ITy.arrow [iArr1 atomPosBullet (atomDollar K), iArr1 atomPos0 (atomSym 1)] (atomDollar K)),
      iArr2 atomPos0 (iArr1 atomPos1 (atomSym 0)) (atomSym 1),
      iArr2 atomPos1 (iArr1 atomPosBullet (atomSym 0)) (atomSym 0)] := rfl

theorem ityBaseDom_eq (R : SSTS) :
    ityBaseDom R = R.map (ityR (maxSymbol R)) ++
      [ityZ0 (maxSymbol R), ityZ1, ityZStar (maxSymbol R)] := rfl

theorem ityBranch_eq (R : SSTS) (pos res : ITy) :
    ityBranch R pos res = iArrList (ityBaseDom R) (iArr1 pos res) := rfl

theorem iGammaBase_eq (R : SSTS) :
    iGammaBase R = ((List.range R.length).map fun k ↦
        (varR k, ityR (maxSymbol R) (R.getD k ⟨0, 0, 0, 0⟩))) ++
      [(varZ0, ityZ0 (maxSymbol R)), (varZ1, ityZ1), (varZStar, ityZStar (maxSymbol R))] := rfl

@[simp] theorem iGammaCtx_zero (R : SSTS) (t : ℕ) : iGammaCtx R 0 t = iGammaBase R := rfl

@[simp] theorem iGammaCtx_succ (R : SSTS) (m t : ℕ) :
    iGammaCtx R (m + 1) t = (varP m, [posAtom m t]) :: iGammaCtx R m t := rfl

theorem iGammaWithY_eq (R : SSTS) (m t : ℕ) :
    iGammaWithY R m t = iGammaCtx R m t ++
      [(varU, [ITy.arrow [ityBranch R atomPosBullet (atomDollar (maxSymbol R)),
        ityBranch R atomPos1 (atomSym 0),
        ityBranch R atomPos0 (atomSym 1)] atomGoal])] := rfl

theorem iGammaCtx_lookup_p_of_lt {R : SSTS} {m j t : ℕ} (hj : j < m) :
    (iGammaCtx R m t).lookup (varP j) = some [posAtom j t] := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [iGammaCtx, List.lookup_cons]
    by_cases hjm : j = m
    · subst hjm; simp
    · have hne : varP j ≠ varP m := by rw [ne_eq, varP_eq_iff]; exact hjm
      simp only [beq_false_of_ne hne]; exact ih (by omega)

private lemma lookup_eq_none_of_forall {l : List (ℕ × List ITy)} {x : ℕ}
    (h : ∀ p ∈ l, p.1 ≠ x) : l.lookup x = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    have hne : x ≠ a := Ne.symm (h (a, b) List.mem_cons_self)
    simp [List.lookup_cons, beq_false_of_ne hne, ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)]

theorem iGammaCtx_lookup_z0 (R : SSTS) (m t : ℕ) :
    (iGammaCtx R m t).lookup varZ0 = some (ityZ0 (maxSymbol R)) := by
  induction m with
  | zero =>
    have hlu : ((List.range R.length).map fun k ↦
        (varR k, ityR (maxSymbol R) (R.getD k ⟨0, 0, 0, 0⟩))).lookup varZ0 = none :=
      lookup_eq_none_of_forall fun p hp ↦ by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp; exact varR_ne_varZ0 k
    rw [iGammaCtx, iGammaBase, List.lookup_append, hlu]
    simp
  | succ m ih =>
    simp [iGammaCtx, List.lookup_cons, beq_false_of_ne (varZ0_ne_varP m), ih]

theorem iGammaCtx_lookup_z1 (R : SSTS) (m t : ℕ) :
    (iGammaCtx R m t).lookup varZ1 = some ityZ1 := by
  induction m with
  | zero =>
    have hlu : ((List.range R.length).map fun k ↦
        (varR k, ityR (maxSymbol R) (R.getD k ⟨0, 0, 0, 0⟩))).lookup varZ1 = none :=
      lookup_eq_none_of_forall fun p hp ↦ by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp; exact varR_ne_varZ1 k
    rw [iGammaCtx, iGammaBase, List.lookup_append, hlu]
    simp [List.lookup_cons, beq_false_of_ne varZ1_ne_varZ0]
  | succ m ih =>
    simp [iGammaCtx, List.lookup_cons, beq_false_of_ne (varZ1_ne_varP m), ih]

theorem iGammaCtx_lookup_zStar (R : SSTS) (m t : ℕ) :
    (iGammaCtx R m t).lookup varZStar = some (ityZStar (maxSymbol R)) := by
  induction m with
  | zero =>
    have hlu : ((List.range R.length).map fun k ↦
        (varR k, ityR (maxSymbol R) (R.getD k ⟨0, 0, 0, 0⟩))).lookup varZStar = none :=
      lookup_eq_none_of_forall fun p hp ↦ by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp; exact varR_ne_varZStar k
    rw [iGammaCtx, iGammaBase, List.lookup_append, hlu]
    simp [List.lookup_cons, beq_false_of_ne varZStar_ne_varZ0, beq_false_of_ne varZStar_ne_varZ1]
  | succ m ih =>
    simp [iGammaCtx, List.lookup_cons, beq_false_of_ne (varZStar_ne_varP m), ih]

theorem iGammaCtx_lookup_r {R : SSTS} {k : ℕ} (hk : k < R.length) (m t : ℕ) :
    (iGammaCtx R m t).lookup (varR k) = some (ityR (maxSymbol R) R[k]) := by
  induction m with
  | zero =>
    have hmem : (varR k, ityR (maxSymbol R) R[k]) ∈ (List.range R.length).map fun j ↦
        (varR j, ityR (maxSymbol R) (R.getD j ⟨0, 0, 0, 0⟩)) :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr hk, by simp [List.getD_eq_getElem?_getD, hk]⟩
    have hnd : (((List.range R.length).map fun j ↦
        (varR j, ityR (maxSymbol R) (R.getD j ⟨0, 0, 0, 0⟩))).map Prod.fst).Nodup := by
      rw [List.map_map]
      exact List.Nodup.map (fun a b h ↦ by simpa only [Function.comp_apply, varR_eq_iff] using h)
        List.nodup_range
    have hlu : (((List.range R.length).map fun j ↦
        (varR j, ityR (maxSymbol R) (R.getD j ⟨0, 0, 0, 0⟩)))).lookup (varR k) =
        some (ityR (maxSymbol R) R[k]) := by
      have haux : ∀ (l : List (ℕ × List ITy)) (a : ℕ) (v : List ITy),
          (l.map Prod.fst).Nodup → (a, v) ∈ l → l.lookup a = some v := by
        intro l; induction l with
        | nil => intro _ _ _ h; cases h
        | cons p ps ihp =>
          rcases p with ⟨b, w⟩
          intro a v hnd' hm
          rcases List.mem_cons.mp hm with h | hm'
          · rcases h with ⟨rfl, rfl⟩; simp
          · have hne : a ≠ b := fun c ↦
              (List.nodup_cons.mp hnd').1 (List.mem_map.mpr ⟨(a, v), hm', c⟩)
            simp [List.lookup_cons, beq_false_of_ne hne, ihp a v (List.nodup_cons.mp hnd').2 hm']
      exact haux _ _ _ hnd hmem
    rw [iGammaCtx, iGammaBase, List.lookup_append, hlu]
    rfl
  | succ m ih =>
    simp [iGammaCtx, List.lookup_cons, beq_false_of_ne (varR_ne_varP k m), ih]

theorem iGammaCtx_keys (R : SSTS) (m t : ℕ) {p : ℕ × List ITy} (hp : p ∈ iGammaCtx R m t) :
    (∃ j < m, p.1 = varP j ∧ p.2 = [posAtom j t]) ∨
    (∃ k, ∃ hk : k < R.length, p.1 = varR k ∧ p.2 = ityR (maxSymbol R) R[k]) ∨
    (p.1 = varZ0 ∧ p.2 = ityZ0 (maxSymbol R)) ∨
    (p.1 = varZ1 ∧ p.2 = ityZ1) ∨
    (p.1 = varZStar ∧ p.2 = ityZStar (maxSymbol R)) := by
  induction m with
  | zero =>
    simp only [iGammaCtx, iGammaBase, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨k, hk, rfl, by simp [List.getD_eq_getElem?_getD, hk]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  | succ m ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inl ⟨m, Nat.lt_succ_self m, rfl, rfl⟩
    · rcases ih hp' with ⟨j, hj, h1, h2⟩ | hrest
      · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      · exact Or.inr hrest

theorem iGammaWithY_dom_fresh (R : SSTS) (m t : ℕ) :
    varP m ∉ iCtxDom (iGammaWithY R m t) := by
  intro hc
  obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  simp only [iGammaWithY, List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · rcases iGammaCtx_keys R m t hp with
        ⟨j, hj, h1, _⟩ | ⟨k, _, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1, varP_eq_iff] at hpeq; omega
    · exact varR_ne_varP k m (h1 ▸ hpeq)
    · exact varZ0_ne_varP m (h1 ▸ hpeq)
    · exact varZ1_ne_varP m (h1 ▸ hpeq)
    · exact varZStar_ne_varP m (h1 ▸ hpeq)
  · exact varU_ne_varP m hpeq

theorem iGammaCtx_dom_fresh (R : SSTS) (m t : ℕ) :
    varP m ∉ iCtxDom (iGammaCtx R m t) := fun hc ↦
  iGammaWithY_dom_fresh R m t (by
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, List.mem_append_left _ hp, hpeq⟩))


/-! ### Soundness of `uniformITy R` (`ITyInhabited (uniformITy R) → SSTS01 R`) -/

theorem mem_ityR_iff {K : ℕ} {r : SSTSRule} {φ : ITy} :
    φ ∈ ityR K r ↔
      φ = iArr2 atomPos1 (atomSym r.c) (atomSym r.a) ∨
      φ = iArr2 atomPos0 (atomSym r.d) (atomSym r.b) ∨
      ∃ s ≤ K, φ = iArr2 atomPosBullet (atomSym s) (atomSym s) := by
  simp only [ityR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range]
  constructor
  · rintro ((h | h) | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨s, by omega, h.symm⟩)
  · rintro (h | h | ⟨s, hs, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨s, by omega, h.symm⟩

theorem iGammaWithY_assump_cases {R : SSTS} {m t x : ℕ} {θ : ITy}
    (h : HasAssump (iGammaWithY R m t) x θ) :
    (∃ j < m, x = varP j ∧ θ = posAtom j t) ∨
    (∃ k, ∃ hk : k < R.length, x = varR k ∧ θ ∈ ityR (maxSymbol R) R[k]) ∨
    (x = varZ0 ∧ θ ∈ ityZ0 (maxSymbol R)) ∨
    (x = varZ1 ∧ θ = atomSym 1) ∨
    (x = varZStar ∧ θ ∈ ityZStar (maxSymbol R)) ∨
    (x = varU ∧ θ = ITy.arrow [ityBranch R atomPosBullet (atomDollar (maxSymbol R)),
      ityBranch R atomPos1 (atomSym 0),
      ityBranch R atomPos0 (atomSym 1)] atomGoal) := by
  obtain ⟨θs, hlu, hθ⟩ := h
  have hmem := mem_of_lookup_eq_some hlu
  simp only [iGammaWithY, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hm | hm
  · rcases iGammaCtx_keys R m t hm with
        ⟨j, hj, h1, h2⟩ | ⟨k, hk, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      dsimp only at h1 h2
    · rw [h2] at hθ; exact Or.inl ⟨j, hj, h1, List.mem_singleton.mp hθ⟩
    · rw [h2] at hθ; exact Or.inr (Or.inl ⟨k, hk, h1, hθ⟩)
    · rw [h2] at hθ; exact Or.inr (Or.inr (Or.inl ⟨h1, hθ⟩))
    · rw [h2] at hθ; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, List.mem_singleton.mp hθ⟩)))
    · rw [h2] at hθ; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hθ⟩))))
  · injection hm with h1 h2
    rw [h2] at hθ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, List.mem_singleton.mp hθ⟩))))

theorem isPosAtom_cases {a : ITy} (h : a = atomPosBullet ∨ a = atomPos0 ∨ a = atomPos1) :
    (∀ s, a ≠ atomSym s) ∧ a ≠ atomGoal ∧ ∀ ds c, a ≠ ITy.arrow ds c := by
  rcases h with rfl | rfl | rfl <;>
    refine ⟨fun s heq ↦ ?_, by decide, fun _ _ heq ↦ by cases heq⟩ <;>
    (simp only [atomPosBullet, atomPos0, atomPos1, atomSym] at heq; injection heq with h; omega)

theorem posAtom_isPos (j t : ℕ) :
    posAtom j t = atomPosBullet ∨ posAtom j t = atomPos0 ∨ posAtom j t = atomPos1 := by
  unfold posAtom; split_ifs <;> simp

theorem normal_pos_is_varP {R : SSTS} {m t : ℕ} {A : LTerm} {pa : ITy}
    (hpa : pa = atomPosBullet ∨ pa = atomPos0 ∨ pa = atomPos1)
    (hnorm : IsNormal A) (hty : ITyping (iGammaWithY R m t) A pa) :
    ∃ j < m, A = fvar (varP j) ∧ posAtom j t = pa := by
  rcases hnorm.cases hty.lc with ⟨M₀, rfl, _⟩ | ⟨x, args, rfl, _⟩
  · cases hty with | abs _ _ => exact absurd rfl ((isPosAtom_cases hpa).2.2 _ _)
  · obtain ⟨φss, hlen, hx, _⟩ := ityping_multiApp_fvar_inv hty
    rcases iGammaWithY_assump_cases hx with
        ⟨j, hj, rfl, heq⟩ | ⟨k, _, rfl, hmem⟩ | ⟨rfl, hmem⟩ | ⟨rfl, heq⟩ | ⟨rfl, hmem⟩ | ⟨rfl, heq⟩
    · cases φss with
      | nil =>
        cases args with
        | nil => exact ⟨j, hj, rfl, heq.symm⟩
        | cons _ _ => simp at hlen
      | cons _ _ => exact absurd heq ((isPosAtom_cases (posAtom_isPos j t)).2.2 _ _).symm
    · have hfalse : False := by
        rcases mem_ityR_iff.mp hmem with h | h | ⟨s, _, h⟩ <;>
        · cases φss with
          | nil => exact (isPosAtom_cases hpa).2.2 _ _ h
          | cons _ t1 => cases t1 with
            | nil =>
              simp only [iArrList_cons, iArrList_nil, iArr2] at h
              injection h with _ h'
              exact (isPosAtom_cases hpa).2.2 _ _ h'
            | cons _ t2 => cases t2 with
              | nil => cases h with | _ => exact (isPosAtom_cases hpa).1 _ rfl
              | cons _ _ => cases h
      exact hfalse.elim
    · have hfalse : False := by
        simp only [ityZ0, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h <;>
        · cases φss with
          | nil => exact (isPosAtom_cases hpa).2.2 _ _ h
          | cons _ t1 => cases t1 with
            | nil =>
              simp only [iArrList_cons, iArrList_nil, iArr2] at h
              injection h with _ h'
              exact (isPosAtom_cases hpa).2.2 _ _ h'
            | cons _ t2 => cases t2 with
              | nil => cases h with | _ => exact (isPosAtom_cases hpa).1 _ rfl
              | cons _ _ => cases h
      exact hfalse.elim
    · cases φss with
      | nil => exact absurd heq ((isPosAtom_cases hpa).1 1)
      | cons _ _ => cases heq
    · have hfalse : False := by
        simp only [ityZStar, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h <;>
        · cases φss with
          | nil => exact (isPosAtom_cases hpa).2.2 _ _ h
          | cons _ t1 => cases t1 with
            | nil =>
              simp only [iArrList_cons, iArrList_nil, iArr2] at h
              injection h with _ h'
              exact (isPosAtom_cases hpa).2.2 _ _ h'
            | cons _ t2 => cases t2 with
              | nil => cases h with | _ => exact (isPosAtom_cases hpa).1 _ rfl
              | cons _ _ => cases h
      exact hfalse.elim
    · cases φss with
      | nil => exact absurd heq ((isPosAtom_cases hpa).2.2 _ _)
      | cons _ t1 => cases t1 with
        | nil => cases heq; exact absurd rfl (isPosAtom_cases hpa).2.1
        | cons _ _ => cases heq

theorem normal_posArrow_is_abs {R : SSTS} {m t : ℕ} {B : LTerm} {pa res : ITy}
    (hpa : pa = atomPosBullet ∨ pa = atomPos0 ∨ pa = atomPos1)
    (hres : ∀ ds c, res ≠ ITy.arrow ds c)
    (hnorm : IsNormal B) (hty : ITyping (iGammaWithY R m t) B (iArr1 pa res)) :
    ∃ B₀ : LTerm, B = B₀.abs := by
  rcases hnorm.cases hty.lc with ⟨B₀, rfl, _⟩ | ⟨x, args, rfl, _⟩
  · exact ⟨B₀, rfl⟩
  · obtain ⟨φss, _, hx, _⟩ := ityping_multiApp_fvar_inv hty
    rcases iGammaWithY_assump_cases hx with
        ⟨j, _, rfl, heq⟩ | ⟨k, _, rfl, hmem⟩ | ⟨rfl, hmem⟩ | ⟨rfl, heq⟩ | ⟨rfl, hmem⟩ | ⟨rfl, heq⟩
    · cases φss with
      | nil => exact absurd heq.symm ((isPosAtom_cases (posAtom_isPos j t)).2.2 _ _)
      | cons _ _ => exact absurd heq.symm ((isPosAtom_cases (posAtom_isPos j t)).2.2 _ _)
    · rcases mem_ityR_iff.mp hmem with h | h | ⟨s, _, h⟩ <;>
      · cases φss with
        | nil =>
          simp only [iArrList_nil, iArr1, iArr2] at h
          injection h with _ h'; exact absurd h' (hres _ _)
        | cons _ t1 => cases t1 with
          | nil =>
            simp only [iArrList_nil, iArrList_cons, iArr2, iArr1] at h
            injection h with _ h'; injection h' with hdom _
            injection hdom with hpa' _
            exact absurd hpa' ((isPosAtom_cases hpa).1 _)
          | cons _ t2 =>
            simp only [iArrList_cons, iArr2, iArr1] at h
            injection h with _ h'; injection h' with _ h''
            cases t2 <;> cases h''
    · simp only [ityZ0, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h <;>
      · cases φss with
        | nil =>
          simp only [iArrList_nil, iArr1, iArr2] at h
          injection h with _ h'; exact absurd h' (hres _ _)
        | cons _ t1 => cases t1 with
          | nil =>
            simp only [iArrList_nil, iArrList_cons, iArr2, iArr1] at h
            injection h with _ h'; injection h' with hdom _
            injection hdom with hpa' _
            exact absurd hpa' ((isPosAtom_cases hpa).1 _)
          | cons _ t2 =>
            simp only [iArrList_cons, iArr2, iArr1] at h
            injection h with _ h'; injection h' with _ h''
            cases t2 <;> cases h''
    · cases φss <;> cases heq
    · simp only [ityZStar, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h <;>
      · cases φss with
        | nil =>
          simp only [iArrList_nil, iArr1, iArr2] at h
          injection h with _ h'; exact absurd h' (hres _ _)
        | cons _ t1 => cases t1 with
          | nil =>
            simp only [iArrList_nil, iArrList_cons, iArr2, iArr1] at h
            injection h with _ h'; injection h' with hdom _
            injection hdom with hpa' _
            exact absurd hpa' ((isPosAtom_cases hpa).2.2 _ _)
          | cons _ t2 =>
            simp only [iArrList_cons, iArr2, iArr1] at h
            injection h with _ h'; injection h' with _ h''
            cases t2 <;> cases h''
    · cases φss with
      | nil =>
        simp only [iArrList_nil, iArr1] at heq
        injection heq with hdom _
        have hlen := congrArg List.length hdom
        simp at hlen
      | cons _ t1 =>
        simp only [iArrList_cons, iArr1] at heq
        injection heq with _ hc; cases t1 <;> cases hc

theorem ityping_q_sound {R : SSTS} {m : ℕ} :
    ∀ n : ℕ, ∀ N : LTerm, termSize N ≤ n → IsNormal N →
      ∀ a : Fin (m + 1) → ℕ, (∀ i, a i ≤ maxSymbol R) →
      ITyping (iGammaWithY R m 0) N (atomSym 1) →
      (∀ i : Fin (m + 1), ITyping (iGammaWithY R m (i.1 + 1)) N (atomSym (a i))) →
      SSTSRewrites R (List.ofFn a) (List.replicate (m + 1) 1) := by
  intro n
  induction n with
  | zero => intro N hsz; have := termSize_pos N; omega
  | succ n ih =>
    intro N hsz hnorm a ha h0 hi
    rcases hnorm.cases h0.lc with ⟨N₀, rfl, _⟩ | ⟨x, args, rfl, hargs_norm⟩
    · cases h0
    · obtain ⟨φss0, hlen0, hx0, hargs0⟩ := ityping_multiApp_fvar_inv h0
      rcases iGammaWithY_assump_cases hx0 with
          ⟨j, _, rfl, heq⟩ | ⟨k, hk, rfl, hmem0⟩ | ⟨rfl, hmem0⟩ | ⟨rfl, heq0⟩ |
          ⟨rfl, hmem0⟩ | ⟨rfl, heq0⟩
      · cases φss0 with
        | nil => exact absurd heq.symm ((isPosAtom_cases (posAtom_isPos j 0)).1 1)
        | cons _ _ => exact absurd heq.symm ((isPosAtom_cases (posAtom_isPos j 0)).2.2 _ _)
      · -- `fvar (varR k)` applied to 2 arguments `[A, N']`:
        have hlen2 : φss0.length = 2 := by
          rcases mem_ityR_iff.mp hmem0 with h | h | ⟨s, _, h⟩ <;>
          · cases φss0 with
            | nil => cases h
            | cons _ t1 => cases t1 with
              | nil => cases h
              | cons _ t2 => cases t2 with
                | nil => rfl
                | cons _ _ => cases h
        cases args with
        | nil => rw [hlen2] at hlen0; simp at hlen0
        | cons A t1 => cases t1 with
          | nil => rw [hlen2] at hlen0; simp at hlen0
          | cons N' t2 => cases t2 with
            | cons _ _ => rw [hlen2] at hlen0; simp at hlen0
            | nil =>
              have hA_norm : IsNormal A := hargs_norm A List.mem_cons_self
              have hN'_norm : IsNormal N' :=
                hargs_norm N' (List.mem_cons_of_mem _ List.mem_cons_self)
              have hN'_sz : termSize N' ≤ n := by
                simp only [multiApp, termSize_app] at hsz; omega
              -- At `t = 0`: every `p_j` has type `•`, so `r_k` uses `• → 1 → 1`:
              have h0_info : ∃ j < m, A = fvar (varP j) ∧
                  ITyping (iGammaWithY R m 0) N' (atomSym 1) := by
                cases φss0 with
                | nil => simp at hlen2
                | cons d0 t1' => cases t1' with
                  | nil => simp at hlen2
                  | cons d1 t2' => cases t2' with
                    | cons _ _ => simp at hlen2
                    | nil =>
                      rcases mem_ityR_iff.mp hmem0 with h | h | ⟨s, _, h⟩
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with hd0 hrest; subst hd0
                        have hA1 : ITyping (iGammaWithY R m 0) A atomPos1 :=
                          hargs0 0 (by simp) _ List.mem_cons_self
                        obtain ⟨j, _, _, hpos⟩ :=
                          normal_pos_is_varP (Or.inr (Or.inr rfl)) hA_norm hA1
                        simp [posAtom, atomPosBullet, atomPos1] at hpos
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with hd0 hrest; subst hd0
                        have hA0 : ITyping (iGammaWithY R m 0) A atomPos0 :=
                          hargs0 0 (by simp) _ List.mem_cons_self
                        obtain ⟨j, _, _, hpos⟩ :=
                          normal_pos_is_varP (Or.inr (Or.inl rfl)) hA_norm hA0
                        simp [posAtom, atomPosBullet, atomPos0] at hpos
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with hd0 hrest; subst hd0
                        injection hrest with hd1 hcod; subst hd1
                        have hs1 : s = 1 := by
                          unfold atomSym at hcod; injection hcod with h'; omega
                        subst hs1
                        have hAb : ITyping (iGammaWithY R m 0) A atomPosBullet :=
                          hargs0 0 (by simp) _ List.mem_cons_self
                        obtain ⟨j, hj, rfl, _⟩ := normal_pos_is_varP (Or.inl rfl) hA_norm hAb
                        exact ⟨j, hj, rfl, hargs0 1 (by simp) _ List.mem_cons_self⟩
              obtain ⟨j, hj, rfl, hN'_0⟩ := h0_info
              have hbd := rule_le_maxSymbol (List.getElem_mem hk)
              let b : Fin (m + 1) → ℕ := fun i ↦
                if i.1 = j then R[k].c else if i.1 = j + 1 then R[k].d else a i
              have ha_j : a ⟨j, by omega⟩ = R[k].a := by
                have hij := hi ⟨j, by omega⟩
                obtain ⟨φss, hlen, hxj, hargsj⟩ := ityping_multiApp_fvar_inv hij
                cases φss with
                | nil => simp at hlen
                | cons d0 t1' => cases t1' with
                  | nil => simp at hlen
                  | cons d1 t2' => cases t2' with
                    | cons _ _ => simp at hlen
                    | nil =>
                      have hmemj : iArrList [d0, d1] (atomSym (a ⟨j, by omega⟩)) ∈
                          ityR (maxSymbol R) R[k] := by
                        obtain ⟨θs, hlu, hθ⟩ := hxj
                        have hlu' : (iGammaWithY R m (j + 1)).lookup (varR k) =
                            some (ityR (maxSymbol R) R[k]) := by
                          simp [iGammaWithY, List.lookup_append, iGammaCtx_lookup_r hk]
                        rw [hlu'] at hlu; injection hlu with h'; exact h' ▸ hθ
                      rcases mem_ityR_iff.mp hmemj with h | h | ⟨s, _, h⟩
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with _ hrest; injection hrest with _ hcod
                        unfold atomSym at hcod; injection hcod with h'; omega
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with hd0 _; subst hd0
                        have hA := hargsj 0 (by simp) _ List.mem_cons_self
                        cases hA with
                        | var hlu hmem =>
                          have hlu' : (iGammaWithY R m (j + 1)).lookup (varP j) =
                              some [posAtom j (j + 1)] := by
                            simp [iGammaWithY, List.lookup_append, iGammaCtx_lookup_p_of_lt hj]
                          rw [hlu'] at hlu; injection hlu with h'; subst h'
                          simp [posAtom, atomPos0, atomPos1] at hmem
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with hd0 _; subst hd0
                        have hA := hargsj 0 (by simp) _ List.mem_cons_self
                        cases hA with
                        | var hlu hmem =>
                          have hlu' : (iGammaWithY R m (j + 1)).lookup (varP j) =
                              some [posAtom j (j + 1)] := by
                            simp [iGammaWithY, List.lookup_append, iGammaCtx_lookup_p_of_lt hj]
                          rw [hlu'] at hlu; injection hlu with h'; subst h'
                          simp [posAtom, atomPosBullet, atomPos1] at hmem
              have ha_j1 : a ⟨j + 1, by omega⟩ = R[k].b := by
                have hij := hi ⟨j + 1, by omega⟩
                obtain ⟨φss, hlen, hxj, hargsj⟩ := ityping_multiApp_fvar_inv hij
                cases φss with
                | nil => simp at hlen
                | cons d0 t1' => cases t1' with
                  | nil => simp at hlen
                  | cons d1 t2' => cases t2' with
                    | cons _ _ => simp at hlen
                    | nil =>
                      have hmemj : iArrList [d0, d1] (atomSym (a ⟨j + 1, by omega⟩)) ∈
                          ityR (maxSymbol R) R[k] := by
                        obtain ⟨θs, hlu, hθ⟩ := hxj
                        have hlu' : (iGammaWithY R m (j + 1 + 1)).lookup (varR k) =
                            some (ityR (maxSymbol R) R[k]) := by
                          simp [iGammaWithY, List.lookup_append, iGammaCtx_lookup_r hk]
                        rw [hlu'] at hlu; injection hlu with h'; exact h' ▸ hθ
                      rcases mem_ityR_iff.mp hmemj with h | h | ⟨s, _, h⟩
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with hd0 _; subst hd0
                        have hA := hargsj 0 (by simp) _ List.mem_cons_self
                        cases hA with
                        | var hlu hmem =>
                          have hlu' : (iGammaWithY R m (j + 1 + 1)).lookup (varP j) =
                              some [posAtom j (j + 1 + 1)] := by
                            simp [iGammaWithY, List.lookup_append, iGammaCtx_lookup_p_of_lt hj]
                          rw [hlu'] at hlu; injection hlu with h'; subst h'
                          simp [posAtom, atomPos0, atomPos1] at hmem
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with _ hrest; injection hrest with _ hcod
                        unfold atomSym at hcod; injection hcod with h'; omega
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with hd0 _; subst hd0
                        have hA := hargsj 0 (by simp) _ List.mem_cons_self
                        cases hA with
                        | var hlu hmem =>
                          have hlu' : (iGammaWithY R m (j + 1 + 1)).lookup (varP j) =
                              some [posAtom j (j + 1 + 1)] := by
                            simp [iGammaWithY, List.lookup_append, iGammaCtx_lookup_p_of_lt hj]
                          rw [hlu'] at hlu; injection hlu with h'; subst h'
                          simp [posAtom, atomPosBullet, atomPos0] at hmem
              have hN'_i : ∀ i : Fin (m + 1),
                  ITyping (iGammaWithY R m (i.1 + 1)) N' (atomSym (b i)) := by
                intro i
                obtain ⟨φss, hlen, hxi, hargsi⟩ := ityping_multiApp_fvar_inv (hi i)
                cases φss with
                | nil => simp at hlen
                | cons d0 t1' => cases t1' with
                  | nil => simp at hlen
                  | cons d1 t2' => cases t2' with
                    | cons _ _ => simp at hlen
                    | nil =>
                      have hmemi : iArrList [d0, d1] (atomSym (a i)) ∈
                          ityR (maxSymbol R) R[k] := by
                        obtain ⟨θs, hlu, hθ⟩ := hxi
                        have hlu' : (iGammaWithY R m (i.1 + 1)).lookup (varR k) =
                            some (ityR (maxSymbol R) R[k]) := by
                          simp [iGammaWithY, List.lookup_append, iGammaCtx_lookup_r hk]
                        rw [hlu'] at hlu; injection hlu with h'; exact h' ▸ hθ
                      have hA := hargsi 0 (by simp)
                      have hN' := hargsi 1 (by simp)
                      have hluP : (iGammaWithY R m (i.1 + 1)).lookup (varP j) =
                          some [posAtom j (i.1 + 1)] := by
                        simp [iGammaWithY, List.lookup_append, iGammaCtx_lookup_p_of_lt hj]
                      rcases mem_ityR_iff.mp hmemi with h | h | ⟨s, _, h⟩
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with hd0 hrest; subst hd0
                        injection hrest with hd1 _; subst hd1
                        cases hA _ List.mem_cons_self with
                        | var hlu hmem =>
                          rw [hluP] at hlu; injection hlu with h'; subst h'
                          simp only [List.mem_singleton] at hmem
                          have hij : i.1 = j := by
                            unfold posAtom at hmem
                            split_ifs at hmem with h1 h2
                            · omega
                            · simp [atomPos0, atomPos1] at hmem
                            · simp [atomPosBullet, atomPos1] at hmem
                          simpa [b, hij] using hN' _ List.mem_cons_self
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with hd0 hrest; subst hd0
                        injection hrest with hd1 _; subst hd1
                        cases hA _ List.mem_cons_self with
                        | var hlu hmem =>
                          rw [hluP] at hlu; injection hlu with h'; subst h'
                          simp only [List.mem_singleton] at hmem
                          have hij1 : i.1 = j + 1 := by
                            unfold posAtom at hmem
                            split_ifs at hmem with h1 h2
                            · simp [atomPos0, atomPos1] at hmem
                            · omega
                            · simp [atomPosBullet, atomPos0] at hmem
                          have hne : i.1 ≠ j := by omega
                          simpa [b, hne, hij1] using hN' _ List.mem_cons_self
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with hd0 hrest; subst hd0
                        injection hrest with hd1 hcod; subst hd1
                        have hsa : s = a i := by
                          unfold atomSym at hcod; injection hcod with h'; omega
                        subst hsa
                        cases hA _ List.mem_cons_self with
                        | var hlu hmem =>
                          rw [hluP] at hlu; injection hlu with h'; subst h'
                          simp only [List.mem_singleton] at hmem
                          have hne1 : i.1 ≠ j := by
                            intro c; rw [c] at hmem; simp [posAtom, atomPosBullet, atomPos1] at hmem
                          have hne2 : i.1 ≠ j + 1 := by
                            intro c; rw [c] at hmem; simp [posAtom, atomPosBullet, atomPos0] at hmem
                          simpa [b, hne1, hne2] using hN' _ List.mem_cons_self
              have hb_le : ∀ i : Fin (m + 1), b i ≤ maxSymbol R := fun i ↦ by
                simp only [b]; split_ifs <;> first | exact ha i | omega
              have hrew := ih N' hN'_sz hN'_norm b hb_le hN'_0 hN'_i
              have hstep : SSTSStep R (List.ofFn a) (List.ofFn b) := by
                rw [sstsStep_iff_index]
                refine ⟨by simp, R[k], List.getElem_mem hk, j, by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
                · rw [List.getElem?_eq_getElem (by simp; omega)]
                  simp only [List.getElem_ofFn, ha_j]
                · rw [List.getElem?_eq_getElem (by simp; omega)]
                  simp only [List.getElem_ofFn, ha_j1]
                · rw [List.getElem?_eq_getElem (by simp; omega)]
                  simp only [List.getElem_ofFn, b, ↓reduceIte]
                · rw [List.getElem?_eq_getElem (by simp; omega)]
                  simp only [List.getElem_ofFn, b, show j + 1 ≠ j by omega, ↓reduceIte]
                · intro i hne1 hne2
                  by_cases hlt : i < m + 1
                  · rw [List.getElem?_eq_getElem (by simp; omega),
                      List.getElem?_eq_getElem (by simp; omega)]
                    simp only [List.getElem_ofFn, b, hne1, hne2, ↓reduceIte]
                  · rw [List.getElem?_eq_none (by simp; omega),
                      List.getElem?_eq_none (by simp; omega)]
              exact Relation.ReflTransGen.head hstep hrew
      · -- `z_0` cannot return `atomSym 1` when all `p_j : atomPosBullet` (`t = 0`)!
        exfalso
        simp only [ityZ0, List.mem_cons, List.not_mem_nil, or_false] at hmem0
        rcases hmem0 with h | h | h | h
        · cases φss0 with
          | nil => cases h
          | cons _ t1 => cases t1 with
            | nil => cases h
            | cons _ t2 => cases t2 with
              | nil =>
                simp only [iArrList_cons, iArrList_nil, iArr2] at h
                injection h with _ hr; injection hr with _ hc
                unfold atomSym at hc; cases hc
              | cons _ _ => cases h
        · cases φss0 with
          | nil => cases h
          | cons _ t1 => cases t1 with
            | nil => cases h
            | cons _ t2 => cases t2 with
              | nil =>
                simp only [iArrList_cons, iArrList_nil, iArr2] at h
                injection h with _ hr; injection hr with _ hc
                unfold atomDollar atomSym at hc; injection hc with h'
                have := maxSymbol_pos R; omega
              | cons _ _ => cases h
        · cases φss0 with
          | nil => cases h
          | cons d0 t1 => cases t1 with
            | nil => cases h
            | cons d1 t2 => cases t2 with
              | nil =>
                simp only [iArrList_cons, iArrList_nil, iArr2] at h
                injection h with hd0 _; subst hd0
                cases args with
                | nil => simp at hlen0
                | cons A _ =>
                  have hA0 := hargs0 0 (by simp) _ List.mem_cons_self
                  obtain ⟨j, _, _, hpos⟩ :=
                    normal_pos_is_varP (Or.inr (Or.inl rfl)) (hargs_norm A List.mem_cons_self) hA0
                  simp [posAtom, atomPosBullet, atomPos0] at hpos
              | cons _ _ => cases h
        · cases φss0 with
          | nil => cases h
          | cons _ t1 => cases t1 with
            | nil => cases h
            | cons _ t2 => cases t2 with
              | nil =>
                simp only [iArrList_cons, iArrList_nil, iArr2] at h
                injection h with _ hr; injection hr with _ hc
                unfold atomSym at hc; cases hc
              | cons _ _ => cases h
      · -- `z_1`: `args = []`, so every `a i = 1`!
        cases φss0 with
        | cons _ _ => cases heq0
        | nil =>
          cases args with
          | cons _ _ => simp at hlen0
          | nil =>
            have ha1 : ∀ i : Fin (m + 1), a i = 1 := fun i ↦ by
              cases hi i with
              | var hlu hmem =>
                have hlu' : (iGammaWithY R m (i.1 + 1)).lookup varZ1 = some ityZ1 := by
                  simp [iGammaWithY, List.lookup_append, iGammaCtx_lookup_z1]
                rw [hlu'] at hlu; injection hlu with h'; subst h'
                simp only [ityZ1, List.mem_singleton] at hmem
                unfold atomSym at hmem; injection hmem with h''; omega
            have hEq : List.ofFn a = List.replicate (m + 1) 1 := by
              apply List.ext_getElem
              · simp
              · intro k h1 _
                have hk : k < m + 1 := by simpa only [List.length_ofFn] using h1
                simp only [List.getElem_ofFn, List.getElem_replicate, ha1 ⟨k, hk⟩]
            rw [hEq]
      · -- `z_*` cannot return `atomSym 1` when all `p_j : atomPosBullet` (`t = 0`)!
        exfalso
        simp only [ityZStar, List.mem_cons, List.not_mem_nil, or_false] at hmem0
        rcases hmem0 with h | h | h | h
        · cases φss0 with
          | nil => cases h
          | cons _ t1 => cases t1 with
            | nil => cases h
            | cons _ t2 => cases t2 with
              | nil =>
                simp only [iArrList_cons, iArrList_nil, iArr2] at h
                injection h with _ hr; injection hr with _ hc
                unfold atomSym at hc; cases hc
              | cons _ _ => cases h
        · cases φss0 with
          | nil => cases h
          | cons _ t1 => cases t1 with
            | nil => cases h
            | cons _ t2 => cases t2 with
              | nil =>
                simp only [iArrList_cons, iArrList_nil] at h
                injection h with _ hr; injection hr with _ hc
                unfold atomDollar atomSym at hc; injection hc with h'
                have := maxSymbol_pos R; omega
              | cons _ _ => cases h
        · cases φss0 with
          | nil => cases h
          | cons d0 t1 => cases t1 with
            | nil => cases h
            | cons d1 t2 => cases t2 with
              | nil =>
                simp only [iArrList_cons, iArrList_nil, iArr2] at h
                injection h with hd0 _; subst hd0
                cases args with
                | nil => simp at hlen0
                | cons A _ =>
                  have hA0 := hargs0 0 (by simp) _ List.mem_cons_self
                  obtain ⟨j, _, _, hpos⟩ :=
                    normal_pos_is_varP (Or.inr (Or.inl rfl)) (hargs_norm A List.mem_cons_self) hA0
                  simp [posAtom, atomPosBullet, atomPos0] at hpos
              | cons _ _ => cases h
        · cases φss0 with
          | nil => cases h
          | cons _ t1 => cases t1 with
            | nil => cases h
            | cons _ t2 => cases t2 with
              | nil =>
                simp only [iArrList_cons, iArrList_nil, iArr2] at h
                injection h with _ hr; injection hr with _ hc
                unfold atomSym at hc; cases hc
              | cons _ _ => cases h
      · -- `varU` returns `atomGoal`, never `atomSym 1`!
        exfalso
        cases φss0 with
        | nil => cases heq0
        | cons _ t1 => cases t1 with
          | nil =>
            simp only [iArrList_cons, iArrList_nil] at heq0
            injection heq0 with _ hc; unfold atomGoal atomSym at hc; cases hc
          | cons _ _ => cases heq0


theorem ityping_r_sound {R : SSTS} :
    ∀ n : ℕ, ∀ m : ℕ, 0 < m → ∀ M : LTerm, termSize M ≤ n → IsNormal M →
      ITyping (iGammaWithY R m 0) M (atomDollar (maxSymbol R)) →
      (∀ i : ℕ, 1 ≤ i → i ≤ m → ITyping (iGammaWithY R m i) M (atomSym 0)) →
      ITyping (iGammaWithY R m (m + 1)) M (atomSym 1) →
      SSTS01 R := by
  intro n
  induction n with
  | zero => intro _ _ M hsz; have := termSize_pos M; omega
  | succ n ih =>
    intro m hm M hsz hnorm h0 hmid hlast
    have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
    rcases hnorm.cases h0.lc with ⟨M₀, rfl, _⟩ | ⟨x, args, rfl, hargs_norm⟩
    · cases h0
    · obtain ⟨φss0, hlen0, hx0, hargs0⟩ := ityping_multiApp_fvar_inv h0
      rcases iGammaWithY_assump_cases hx0 with
          ⟨j, _, rfl, heq⟩ | ⟨k, _, rfl, hmem0⟩ | ⟨rfl, hmem0⟩ | ⟨rfl, heq0⟩ |
          ⟨rfl, hmem0⟩ | ⟨rfl, heq0⟩
      · cases φss0 with
        | nil => exact absurd heq.symm ((isPosAtom_cases (posAtom_isPos j 0)).1 _)
        | cons _ _ => exact absurd heq.symm ((isPosAtom_cases (posAtom_isPos j 0)).2.2 _ _)
      · -- `r_k` never returns `atomDollar K`!
        exfalso
        have hbd := rule_le_maxSymbol (List.getElem_mem ‹k < R.length›)
        rcases mem_ityR_iff.mp hmem0 with h | h | ⟨s, hs, h⟩ <;>
        · cases φss0 with
          | nil => cases h
          | cons _ t1 => cases t1 with
            | nil => cases h
            | cons _ t2 => cases t2 with
              | nil =>
                simp only [iArrList_cons, iArrList_nil, iArr2] at h
                injection h with _ hr; injection hr with _ hc
                unfold atomDollar atomSym at hc; injection hc with h'; omega
              | cons _ _ => cases h
      · -- `z_0`: `[A, N]` with `N` typed as `1` at `0` and `0` at `1..m+1`!
        have hlen2 : φss0.length = 2 := by
          simp only [ityZ0, List.mem_cons, List.not_mem_nil, or_false] at hmem0
          rcases hmem0 with h | h | h | h <;>
          · cases φss0 with
            | nil => cases h
            | cons _ t1 => cases t1 with
              | nil => cases h
              | cons _ t2 => cases t2 with
                | nil => rfl
                | cons _ _ => cases h
        cases args with
        | nil => rw [hlen2] at hlen0; simp at hlen0
        | cons A t1 => cases t1 with
          | nil => rw [hlen2] at hlen0; simp at hlen0
          | cons N t2 => cases t2 with
            | cons _ _ => rw [hlen2] at hlen0; simp at hlen0
            | nil =>
              have hN_norm : IsNormal N := hargs_norm N (List.mem_cons_of_mem _ List.mem_cons_self)
              have hN0 : ITyping (iGammaWithY R m 0) N (atomSym 1) := by
                cases φss0 with
                | nil => simp at hlen2
                | cons d0 t1' => cases t1' with
                  | nil => simp at hlen2
                  | cons d1 t2' => cases t2' with
                    | cons _ _ => simp at hlen2
                    | nil =>
                      simp only [ityZ0, List.mem_cons, List.not_mem_nil, or_false] at hmem0
                      rcases hmem0 with h | h | h | h
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with _ hr; injection hr with _ hc
                        unfold atomDollar atomSym at hc; injection hc with h'; omega
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with _ hr; injection hr with hd1 _; subst hd1
                        exact hargs0 1 (by simp) _ List.mem_cons_self
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with _ hr; injection hr with _ hc
                        unfold atomDollar atomSym at hc; injection hc with h'; omega
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with _ hr; injection hr with _ hc
                        unfold atomDollar atomSym at hc; injection hc with h'; omega
              have hNi : ∀ i : Fin (m + 1), ITyping (iGammaWithY R m (i.1 + 1)) N (atomSym 0) := by
                intro i
                by_cases hle : i.1 + 1 ≤ m
                · obtain ⟨φss, hlen, hxi, hargsi⟩ :=
                    ityping_multiApp_fvar_inv (hmid (i.1 + 1) (by omega) hle)
                  cases φss with
                  | nil => simp at hlen
                  | cons d0 t1' => cases t1' with
                    | nil => simp at hlen
                    | cons d1 t2' => cases t2' with
                      | cons _ _ => simp at hlen
                      | nil =>
                        have hmemi : iArrList [d0, d1] (atomSym 0) ∈ ityZ0 (maxSymbol R) := by
                          obtain ⟨θs, hlu, hθ⟩ := hxi
                          have hlu' : (iGammaWithY R m (i.1 + 1)).lookup varZ0 =
                              some (ityZ0 (maxSymbol R)) := by
                            simp [iGammaWithY, List.lookup_append, iGammaCtx_lookup_z0]
                          rw [hlu'] at hlu; injection hlu with h'; exact h' ▸ hθ
                        simp only [ityZ0, List.mem_cons, List.not_mem_nil, or_false] at hmemi
                        rcases hmemi with h | h | h | h
                        · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                          injection h with _ hr; injection hr with hd1 _; subst hd1
                          exact hargsi 1 (by simp) _ List.mem_cons_self
                        · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                          injection h with _ hr; injection hr with _ hc
                          unfold atomDollar atomSym at hc; injection hc with h'; omega
                        · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                          injection h with _ hr; injection hr with _ hc
                          unfold atomSym at hc; injection hc with h'; omega
                        · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                          injection h with _ hr; injection hr with hd1 _; subst hd1
                          exact hargsi 1 (by simp) _ List.mem_cons_self
                · have heq : i.1 + 1 = m + 1 := by omega
                  rw [heq]
                  obtain ⟨φss, hlen, hxi, hargsi⟩ := ityping_multiApp_fvar_inv hlast
                  cases φss with
                  | nil => simp at hlen
                  | cons d0 t1' => cases t1' with
                    | nil => simp at hlen
                    | cons d1 t2' => cases t2' with
                      | cons _ _ => simp at hlen
                      | nil =>
                        have hmemi : iArrList [d0, d1] (atomSym 1) ∈ ityZ0 (maxSymbol R) := by
                          obtain ⟨θs, hlu, hθ⟩ := hxi
                          have hlu' : (iGammaWithY R m (m + 1)).lookup varZ0 =
                              some (ityZ0 (maxSymbol R)) := by
                            simp [iGammaWithY, List.lookup_append, iGammaCtx_lookup_z0]
                          rw [hlu'] at hlu; injection hlu with h'; exact h' ▸ hθ
                        simp only [ityZ0, List.mem_cons, List.not_mem_nil, or_false] at hmemi
                        rcases hmemi with h | h | h | h
                        · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                          injection h with _ hr; injection hr with _ hc
                          unfold atomSym at hc; injection hc with h'; omega
                        · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                          injection h with _ hr; injection hr with _ hc
                          unfold atomDollar atomSym at hc; injection hc with h'; omega
                        · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                          injection h with _ hr; injection hr with hd1 _; subst hd1
                          exact hargsi 1 (by simp) _ List.mem_cons_self
                        · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                          injection h with _ hr; injection hr with _ hc
                          unfold atomSym at hc; injection hc with h'; omega
              have hrew := ityping_q_sound (termSize N) N le_rfl hN_norm (fun _ ↦ 0)
                (fun _ ↦ Nat.zero_le _) hN0 hNi
              have hrep0 :
                  List.ofFn (fun _ : Fin (m + 1) ↦ (0 : ℕ)) = List.replicate (m + 1) 0 := by
                apply List.ext_getElem
                · simp
                · intro i _ _; simp only [List.getElem_ofFn, List.getElem_replicate]
              rw [hrep0] at hrew
              exact (ssts01_iff_exists_pos_succ R).mpr ⟨m, hm, hrew⟩
      · -- `z_1` returns `atomSym 1`, never `atomDollar K`!
        exfalso
        cases φss0 with
        | nil => unfold atomDollar atomSym at heq0; injection heq0 with h'; omega
        | cons _ _ => cases heq0
      · -- `z_*`: `[A, B]` with `B = B₀.abs`, recurse on `B₀ ^ fvar (varP m)` at `m + 1`!
        have hlen2 : φss0.length = 2 := by
          simp only [ityZStar, List.mem_cons, List.not_mem_nil, or_false] at hmem0
          rcases hmem0 with h | h | h | h <;>
          · cases φss0 with
            | nil => cases h
            | cons _ t1 => cases t1 with
              | nil => cases h
              | cons _ t2 => cases t2 with
                | nil => rfl
                | cons _ _ => cases h
        cases args with
        | nil => rw [hlen2] at hlen0; simp at hlen0
        | cons A t1 => cases t1 with
          | nil => rw [hlen2] at hlen0; simp at hlen0
          | cons B t2 => cases t2 with
            | cons _ _ => rw [hlen2] at hlen0; simp at hlen0
            | nil =>
              have hB_norm : IsNormal B := hargs_norm B (List.mem_cons_of_mem _ List.mem_cons_self)
              -- From `h0`: `B` has types `• → $` and `0 → 1`:
              have hB0_both :
                  ITyping (iGammaWithY R m 0) B (iArr1 atomPosBullet (atomDollar (maxSymbol R))) ∧
                  ITyping (iGammaWithY R m 0) B (iArr1 atomPos0 (atomSym 1)) := by
                cases φss0 with
                | nil => simp at hlen2
                | cons d0 t1' => cases t1' with
                  | nil => simp at hlen2
                  | cons d1 t2' => cases t2' with
                    | cons _ _ => simp at hlen2
                    | nil =>
                      simp only [ityZStar, List.mem_cons, List.not_mem_nil, or_false] at hmem0
                      rcases hmem0 with h | h | h | h
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with _ hr; injection hr with _ hc
                        unfold atomDollar atomSym at hc; injection hc with h'; omega
                      · simp only [iArrList_cons, iArrList_nil] at h
                        injection h with _ hr; injection hr with hd1 _; subst hd1
                        exact ⟨hargs0 1 (by simp) _ List.mem_cons_self,
                          hargs0 1 (by simp) _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with _ hr; injection hr with _ hc
                        unfold atomDollar atomSym at hc; injection hc with h'; omega
                      · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                        injection h with _ hr; injection hr with _ hc
                        unfold atomDollar atomSym at hc; injection hc with h'; omega
              obtain ⟨B₀, rfl⟩ := normal_posArrow_is_abs (Or.inl rfl)
                (fun _ _ h ↦ by unfold atomDollar atomSym at h; cases h) hB_norm hB0_both.1
              have hBp_norm : IsNormal (B₀ ^ fvar (varP m)) :=
                isNormal_open_fvar hB0_both.1.lc hB_norm (varP m)
              have hBp_sz : termSize (B₀ ^ fvar (varP m)) ≤ n := by
                have hsz_open := termSize_openRec 0 (varP m) B₀
                simp only [multiApp, termSize_app, termSize_abs] at hsz
                rw [open', hsz_open]; omega
              have hBp_0 : ITyping (iGammaWithY R (m + 1) 0) (B₀ ^ fvar (varP m))
                  (atomDollar (maxSymbol R)) := by
                have h := ityping_abs_open_fresh hB0_both.1 (iGammaWithY_dom_fresh R m 0)
                have hpos : posAtom m 0 = atomPosBullet := by simp [posAtom]
                simpa [iGammaWithY, iGammaCtx, hpos] using h
              have hBp_last : ITyping (iGammaWithY R (m + 1) (m + 1 + 1)) (B₀ ^ fvar (varP m))
                  (atomSym 1) := by
                have h := ityping_abs_open_fresh hB0_both.2 (iGammaWithY_dom_fresh R m 0)
                have hpos : posAtom m (m + 1 + 1) = atomPos0 := by simp [posAtom]
                have hctx : ∀ k, k ≤ m → iGammaCtx R k (m + 1 + 1) = iGammaCtx R k 0 := by
                  intro k; induction k with
                  | zero => intro _; rfl
                  | succ k ihk =>
                    intro hk
                    have hp : posAtom k (m + 1 + 1) = posAtom k 0 := by
                      simp [posAtom, show m + 1 ≠ k by omega, show m ≠ k by omega]
                    simp [iGammaCtx, hp, ihk (by omega)]
                simpa [iGammaWithY, iGammaCtx, hpos, hctx m le_rfl] using h
              have hBp_mid : ∀ i : ℕ, 1 ≤ i → i ≤ m + 1 →
                  ITyping (iGammaWithY R (m + 1) i) (B₀ ^ fvar (varP m)) (atomSym 0) := by
                intro i hi1 him
                by_cases hle : i ≤ m
                · obtain ⟨φss, hlen, hxi, hargsi⟩ :=
                    ityping_multiApp_fvar_inv (hmid i hi1 hle)
                  cases φss with
                  | nil => simp at hlen
                  | cons d0 t1' => cases t1' with
                    | nil => simp at hlen
                    | cons d1 t2' => cases t2' with
                      | cons _ _ => simp at hlen
                      | nil =>
                        have hmemi : iArrList [d0, d1] (atomSym 0) ∈ ityZStar (maxSymbol R) := by
                          obtain ⟨θs, hlu, hθ⟩ := hxi
                          have hlu' : (iGammaWithY R m i).lookup varZStar =
                              some (ityZStar (maxSymbol R)) := by
                            simp [iGammaWithY, List.lookup_append, iGammaCtx_lookup_zStar]
                          rw [hlu'] at hlu; injection hlu with h'; exact h' ▸ hθ
                        have hBb : ITyping (iGammaWithY R m i) B₀.abs
                            (iArr1 atomPosBullet (atomSym 0)) := by
                          simp only [ityZStar, List.mem_cons, List.not_mem_nil, or_false] at hmemi
                          rcases hmemi with h | h | h | h
                          · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                            injection h with _ hr; injection hr with hd1 _; subst hd1
                            exact hargsi 1 (by simp) _ List.mem_cons_self
                          · simp only [iArrList_cons, iArrList_nil] at h
                            injection h with _ hr; injection hr with _ hc
                            unfold atomDollar atomSym at hc; injection hc with h'; omega
                          · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                            injection h with _ hr; injection hr with _ hc
                            unfold atomSym at hc; injection hc with h'; omega
                          · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                            injection h with _ hr; injection hr with hd1 _; subst hd1
                            exact hargsi 1 (by simp) _ List.mem_cons_self
                        have h := ityping_abs_open_fresh hBb (iGammaWithY_dom_fresh R m i)
                        have hpos : posAtom m i = atomPosBullet := by
                          simp [posAtom, show i ≠ m + 1 by omega, show i ≠ m + 2 by omega]
                        simpa [iGammaWithY, iGammaCtx, hpos] using h
                · have heqi : i = m + 1 := by omega
                  subst heqi
                  obtain ⟨φss, hlen, hxi, hargsi⟩ := ityping_multiApp_fvar_inv hlast
                  cases φss with
                  | nil => simp at hlen
                  | cons d0 t1' => cases t1' with
                    | nil => simp at hlen
                    | cons d1 t2' => cases t2' with
                      | cons _ _ => simp at hlen
                      | nil =>
                        have hmemi : iArrList [d0, d1] (atomSym 1) ∈ ityZStar (maxSymbol R) := by
                          obtain ⟨θs, hlu, hθ⟩ := hxi
                          have hlu' : (iGammaWithY R m (m + 1)).lookup varZStar =
                              some (ityZStar (maxSymbol R)) := by
                            simp [iGammaWithY, List.lookup_append, iGammaCtx_lookup_zStar]
                          rw [hlu'] at hlu; injection hlu with h'; exact h' ▸ hθ
                        have hB1 : ITyping (iGammaWithY R m (m + 1)) B₀.abs
                            (iArr1 atomPos1 (atomSym 0)) := by
                          simp only [ityZStar, List.mem_cons, List.not_mem_nil, or_false] at hmemi
                          rcases hmemi with h | h | h | h
                          · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                            injection h with _ hr; injection hr with _ hc
                            unfold atomSym at hc; injection hc with h'; omega
                          · simp only [iArrList_cons, iArrList_nil] at h
                            injection h with _ hr; injection hr with _ hc
                            unfold atomDollar atomSym at hc; injection hc with h'; omega
                          · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                            injection h with _ hr; injection hr with hd1 _; subst hd1
                            exact hargsi 1 (by simp) _ List.mem_cons_self
                          · simp only [iArrList_cons, iArrList_nil, iArr2] at h
                            injection h with _ hr; injection hr with _ hc
                            unfold atomSym at hc; injection hc with h'; omega
                        have h := ityping_abs_open_fresh hB1 (iGammaWithY_dom_fresh R m (m + 1))
                        have hpos : posAtom m (m + 1) = atomPos1 := by simp [posAtom]
                        simpa [iGammaWithY, iGammaCtx, hpos] using h
              exact ih (m + 1) (Nat.succ_pos m) (B₀ ^ fvar (varP m)) hBp_sz hBp_norm
                hBp_0 hBp_mid hBp_last
      · -- `varU` returns `atomGoal`, never `atomDollar K`!
        exfalso
        cases φss0 with
        | nil => cases heq0
        | cons _ t1 => cases t1 with
          | nil =>
            simp only [iArrList_cons, iArrList_nil] at heq0; injection heq0 with _ hc
            unfold atomGoal atomDollar atomSym at hc; injection hc with h'; omega
          | cons _ _ => cases heq0


end Papers.arxiv_2602_02091
