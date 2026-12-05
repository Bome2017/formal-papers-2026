module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17742.WeightFunction
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Polynomiality of Weight Function Coordinates (Section 5.3)

Proves the Section 5.3 polynomiality statement (eq. `\eqref{poly}` of `arXiv:2609.17742v2`):
after multiplying by `(∏ m, z m) ^ r = ∏ m, z m ^ r`, every coordinate `W_{\vec r}(t; z)` of
the weight function is an integer-coefficient polynomial in `(t, z, μ, q)` (cancelling both
the `q`-factorial denominators `[r_i]_{q^2}!` and all pairwise denominators `1 - t_a / t_b`).

## Main declarations

- `WeightPolyVar`, `weightPolyVal`: variable index type and evaluation map for `(t, z, μ, q)`.
- `exists_mvPolynomial_weightCoeffPart`: `(∏ m, z m ^ r) * weightCoeffPart q μ idx t z` is the
  evaluation of an integer multivariate polynomial in `(t, z, μ, q)`.
- `exists_mvPolynomial_weightCoeffSym`: same polynomiality statement for the symmetrized
  weight function `weightCoeffSym q μ idx t z` whenever `[r_i]_{q^2}! ≠ 0`.

## Source correspondence

- Section 5.3, eq. `\eqref{poly}` (lines 1792–1799 of `arXiv:2609.17742v2`), where
  `z_1^r \cdots z_n^r W_{\vec r}(t; z)` matches `(∏ m, z m ^ r) * W_{\vec r}(t; z)` verbatim.
-/

namespace Papers.arxiv_2609_17742

public section

open scoped BigOperators

/-- Variable index set for the polynomial representation of `W_{\vec r}(t; z)` in
`(t, z, μ, q)`: `Fin r` for `t`, first `Fin n` for `z`, second `Fin n` for `μ`, `Unit` for `q`. -/
abbrev WeightPolyVar (n r : ℕ) : Type :=
  Fin r ⊕ Fin n ⊕ Fin n ⊕ Unit

/-- Complex evaluation map sending `WeightPolyVar n r` to `(t, z, μ, q)`. -/
def weightPolyVal {n r : ℕ} (t : Fin r → ℂ) (z μ : Fin n → ℂ) (q : ℂ) :
    WeightPolyVar n r → ℂ
  | Sum.inl j => t j
  | Sum.inr (Sum.inl m) => z m
  | Sum.inr (Sum.inr (Sum.inl m)) => μ m
  | Sum.inr (Sum.inr (Sum.inr ())) => q

theorem weightPolyVal_def {n r : ℕ} (t : Fin r → ℂ) (z μ : Fin n → ℂ) (q : ℂ) :
    weightPolyVal t z μ q = fun v ↦ match v with
      | Sum.inl j => t j
      | Sum.inr (Sum.inl m) => z m
      | Sum.inr (Sum.inr (Sum.inl m)) => μ m
      | Sum.inr (Sum.inr (Sum.inr ())) => q := by
  funext v; rcases v with j | (m | (m | ⟨⟩)) <;> rfl

section VandermondeDivisibility

private noncomputable def substVar {σ : Type*} [DecidableEq σ] (u v : σ) :
    MvPolynomial σ ℤ →+* MvPolynomial σ ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun x ↦ if x = v then MvPolynomial.X u else MvPolynomial.X x)

private theorem substVar_X {σ : Type*} [DecidableEq σ] (u v x : σ) :
    substVar u v (MvPolynomial.X x) = if x = v then MvPolynomial.X u else MvPolynomial.X x := by
  simp [substVar]

private theorem sub_X_dvd_of_substVar_eq_zero {σ : Type*} [DecidableEq σ] {u v : σ}
    (huv : u ≠ v) {P : MvPolynomial σ ℤ} (hP : substVar u v P = 0) :
    (MvPolynomial.X v - MvPolynomial.X u) ∣ P := by
  let e : MvPolynomial σ ℤ ≃+* Polynomial (MvPolynomial {x : σ // x ≠ v} ℤ) :=
    (MvPolynomial.renameEquiv ℤ (Equiv.optionSubtypeNe v).symm).trans
      (MvPolynomial.optionEquivLeft ℤ {x : σ // x ≠ v})
  let ι : MvPolynomial {x : σ // x ≠ v} ℤ →+* MvPolynomial σ ℤ :=
    (MvPolynomial.rename Subtype.val).toRingHom
  have heXv : e (MvPolynomial.X v) = Polynomial.X := by
    simp [e]
  have heXne : ∀ {x : σ} (hx : x ≠ v),
      e (MvPolynomial.X x) = Polynomial.C (MvPolynomial.X ⟨x, hx⟩) := by
    intro x hx
    simp [e, Equiv.optionSubtypeNe_symm_of_ne hx]
  have hcomp : ι.comp ((Polynomial.evalRingHom (MvPolynomial.X ⟨u, huv⟩)).comp e.toRingHom) =
      substVar u v := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ι, e, substVar]
    · intro x
      by_cases hx : x = v
      · subst hx
        simp [ι, substVar, heXv]
      · simp [ι, substVar, heXne hx, hx]
  have hroot : (e P).IsRoot (MvPolynomial.X ⟨u, huv⟩) := by
    apply MvPolynomial.rename_injective (R := ℤ) Subtype.val Subtype.val_injective
    have h1 := RingHom.congr_fun hcomp P
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom] at h1
    change ι (Polynomial.eval (MvPolynomial.X ⟨u, huv⟩) (e.toRingHom P)) = ι 0
    rw [h1, hP, map_zero]
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨e.symm Q, ?_⟩
  apply e.injective
  rw [map_mul, map_sub, heXv, heXne huv, RingEquiv.apply_symm_apply, hQ]

private theorem X_sub_X_ne_zero {σ : Type*} {x y : σ} (hxy : x ≠ y) :
    (MvPolynomial.X x - MvPolynomial.X y : MvPolynomial σ ℤ) ≠ 0 := by
  classical
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun z ↦ if z = x then (1 : ℤ) else 0)) h0
  simp [hxy.symm] at hev

private theorem prod_pairs_dvd_of_substVar_eq_zero {σ : Type*} [DecidableEq σ] {r : ℕ}
    (emb : Fin r → σ) (hemb : Function.Injective emb) {P : MvPolynomial σ ℤ}
    (hP : ∀ u v : Fin r, u < v → substVar (emb u) (emb v) P = 0)
    (L : List (Fin r × Fin r)) (hL_lt : ∀ p ∈ L, p.1 < p.2) (hL_nd : L.Nodup) :
    (L.map fun p ↦ MvPolynomial.X (emb p.2) - MvPolynomial.X (emb p.1)).prod ∣ P := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rcases p with ⟨u, v⟩
    have huv : u < v := hL_lt (u, v) List.mem_cons_self
    have hL_lt' : ∀ q ∈ L, q.1 < q.2 := fun q hq ↦ hL_lt q (List.mem_cons_of_mem _ hq)
    have hnd := List.nodup_cons.mp hL_nd
    obtain ⟨Q, hQ⟩ := ih hL_lt' hnd.2
    have hsubQ : substVar (emb u) (emb v) Q = 0 := by
      have h0 := hP u v huv
      rw [hQ, map_mul] at h0
      have hprod_ne : substVar (emb u) (emb v)
          (L.map fun q ↦ MvPolynomial.X (emb q.2) - MvPolynomial.X (emb q.1)).prod ≠ 0 := by
        rw [map_list_prod]
        refine List.prod_ne_zero fun hx ↦ ?_
        rw [List.mem_map] at hx
        rcases hx with ⟨_, hmem, hzero⟩
        rw [List.mem_map] at hmem
        rcases hmem with ⟨⟨a, b⟩, habL, rfl⟩
        have hab : a < b := hL_lt' (a, b) habL
        have hne_pair : (a, b) ≠ (u, v) := fun heq ↦ hnd.1 (heq ▸ habL)
        rw [map_sub, substVar_X, substVar_X] at hzero
        by_cases hbv : emb b = emb v <;> by_cases hav : emb a = emb v
        · exact absurd (hemb (hav.trans hbv.symm)) (ne_of_lt hab)
        · simp only [hbv, hav, ↓reduceIte] at hzero
          exact X_sub_X_ne_zero (fun h ↦ hne_pair (Prod.ext (hemb h).symm (hemb hbv))) hzero
        · simp only [hbv, hav, ↓reduceIte] at hzero
          exact X_sub_X_ne_zero (fun h ↦ by
            have h1 := hemb h; have h2 := hemb hav; omega) hzero
        · simp only [hbv, hav, ↓reduceIte] at hzero
          exact X_sub_X_ne_zero (fun h ↦ absurd (hemb h) (ne_of_gt hab)) hzero
      exact (mul_eq_zero.mp h0).resolve_left hprod_ne
    obtain ⟨R, hR⟩ := sub_X_dvd_of_substVar_eq_zero (fun h ↦ absurd (hemb h) (ne_of_lt huv)) hsubQ
    refine ⟨R, ?_⟩
    rw [List.map_cons, List.prod_cons, hQ, hR]
    ring

private theorem prod_fin_filter_eq_prod_pair {M : Type*} [CommMonoid M] {r : ℕ}
    (P : Fin r → Fin r → Prop) [∀ a b, Decidable (P a b)] (F : Fin r → Fin r → M) :
    (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ P a b), F a b) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ P p.1 p.2), F p.1 p.2 := by
  rw [← Finset.prod_sigma (s := Finset.univ)
    (t := fun a : Fin r ↦ Finset.univ.filter (fun b ↦ P a b)) (f := fun x ↦ F x.1 x.2)]
  refine Finset.prod_bij (fun x _ ↦ (x.1, x.2)) (fun x hx ↦ by simpa using hx)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
    (fun p hp ↦ ⟨⟨p.1, p.2⟩, by simpa using hp, rfl⟩) (fun _ _ ↦ rfl)

end VandermondeDivisibility

section WeightPolyProof

private noncomputable def varT {n r : ℕ} (j : Fin r) : MvPolynomial (WeightPolyVar n r) ℤ :=
  MvPolynomial.X (Sum.inl j)

private noncomputable def varZ {n r : ℕ} (m : Fin n) : MvPolynomial (WeightPolyVar n r) ℤ :=
  MvPolynomial.X (Sum.inr (Sum.inl m))

private noncomputable def varMu {n r : ℕ} (m : Fin n) : MvPolynomial (WeightPolyVar n r) ℤ :=
  MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl m)))

private noncomputable def varQ {n r : ℕ} : MvPolynomial (WeightPolyVar n r) ℤ :=
  MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ())))

private noncomputable def clearedSitePoly {n r : ℕ} (i : Fin n) (j : Fin r) :
    MvPolynomial (WeightPolyVar n r) ℤ :=
  varT j *
    (∏ i' ∈ Finset.univ.filter (fun i' ↦ i' < i), (varZ i' - varMu i' * varT j)) *
    (∏ i'' ∈ Finset.univ.filter (fun i'' ↦ i < i''), (varMu i'' * varZ i'' - varT j))

private noncomputable def pairPoly {n r : ℕ} {idx : WeightIdx n r} (f : WeightAssign idx)
    (a b : Fin r) : MvPolynomial (WeightPolyVar n r) ℤ :=
  if f.1 a < f.1 b then varT b - varQ ^ 2 * varT a
  else if f.1 b < f.1 a then varQ ^ 2 * varT b - varT a
  else varT b - varT a

private noncomputable def altTermPoly {n r : ℕ} {idx : WeightIdx n r} (f : WeightAssign idx) :
    MvPolynomial (WeightPolyVar n r) ℤ :=
  (∏ j : Fin r, clearedSitePoly (f.1 j) j) *
    ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), pairPoly f a b

private noncomputable def altWeightPoly {n r : ℕ} (idx : WeightIdx n r) :
    MvPolynomial (WeightPolyVar n r) ℤ :=
  (∏ i : Fin n, varQ ^ (idx.1 i * (idx.1 i - 1))) * ∑ f : WeightAssign idx, altTermPoly f

private theorem substVar_varT {n r : ℕ} (u v j : Fin r) :
    substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (varT j) =
      if j = v then varT u else varT j := by
  rw [varT, substVar_X]
  by_cases hj : j = v
  · subst hj; simp [varT]
  · simp [hj]

private theorem substVar_varZ {n r : ℕ} (u v : Fin r) (m : Fin n) :
    substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (varZ m) = varZ m := by
  simp [varZ, substVar_X]

private theorem substVar_varMu {n r : ℕ} (u v : Fin r) (m : Fin n) :
    substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (varMu m) = varMu m := by
  simp [varMu, substVar_X]

private theorem substVar_varQ {n r : ℕ} (u v : Fin r) :
    substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (varQ (n := n)) = varQ := by
  simp [varQ, substVar_X]

private def swapAssign {n r : ℕ} {idx : WeightIdx n r} (u v : Fin r) :
    WeightAssign idx ≃ WeightAssign idx where
  toFun f := ⟨f.1 ∘ Equiv.swap u v, fun i ↦
    (Finset.card_bij (fun j _ ↦ Equiv.swap u v j) (fun _ hj ↦ by simpa using hj)
      (fun _ _ _ _ h ↦ (Equiv.swap u v).injective h)
      (fun j hj ↦ ⟨Equiv.swap u v j, by simpa using hj, by simp⟩)).trans (f.2 i)⟩
  invFun f := ⟨f.1 ∘ Equiv.swap u v, fun i ↦
    (Finset.card_bij (fun j _ ↦ Equiv.swap u v j) (fun _ hj ↦ by simpa using hj)
      (fun _ _ _ _ h ↦ (Equiv.swap u v).injective h)
      (fun j hj ↦ ⟨Equiv.swap u v j, by simpa using hj, by simp⟩)).trans (f.2 i)⟩
  left_inv f := Subtype.ext (funext fun j ↦ by simp)
  right_inv f := Subtype.ext (funext fun j ↦ by simp)

private theorem substVar_clearedSitePoly_swap {n r : ℕ} {u v : Fin r} (i : Fin n) (j : Fin r) :
    substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (clearedSitePoly i (Equiv.swap u v j)) =
      substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (clearedSitePoly i j) := by
  have hT : substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (varT (Equiv.swap u v j)) =
      substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (varT j) := by
    rw [substVar_varT, substVar_varT]
    by_cases hju : j = u
    · subst hju; simp
    · by_cases hjv : j = v
      · subst hjv; simp [Equiv.swap_apply_right]
      · simp [Equiv.swap_apply_of_ne_of_ne hju hjv, hjv]
  simp only [clearedSitePoly, map_mul, map_prod, map_sub, substVar_varZ, substVar_varMu, hT]

private theorem pairPoly_swap_other {n r : ℕ} {idx : WeightIdx n r} (f : WeightAssign idx)
    {u v a b : Fin r} :
    let a' := Equiv.swap u v a
    let b' := Equiv.swap u v b
    substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (pairPoly (swapAssign u v f) a b) =
      if a' < b' then
        substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (pairPoly f a' b')
      else
        -(substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (pairPoly f b' a')) := by
  intro a' b'
  have hfa : (swapAssign u v f).1 a = f.1 a' := rfl
  have hfb : (swapAssign u v f).1 b = f.1 b' := rfl
  have hTa : substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (varT a') =
      substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (varT a) := by
    rw [substVar_varT, substVar_varT]
    by_cases hau : a = u
    · subst hau; simp [a']
    · by_cases hav : a = v
      · subst hav; simp [a', Equiv.swap_apply_right]
      · simp [a', Equiv.swap_apply_of_ne_of_ne hau hav, hav]
  have hTb : substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (varT b') =
      substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (varT b) := by
    rw [substVar_varT, substVar_varT]
    by_cases hbu : b = u
    · subst hbu; simp [b']
    · by_cases hbv : b = v
      · subst hbv; simp [b', Equiv.swap_apply_right]
      · simp [b', Equiv.swap_apply_of_ne_of_ne hbu hbv, hbv]
  split_ifs with hlt
  · unfold pairPoly
    rw [hfa, hfb]
    split_ifs <;> simp only [map_sub, map_mul, map_pow, substVar_varQ, hTa, hTb]
  · unfold pairPoly
    rw [hfa, hfb]
    rcases lt_trichotomy (f.1 a') (f.1 b') with h1 | h2 | h3
    · have h1' : ¬ f.1 b' < f.1 a' := not_lt.mpr (le_of_lt h1)
      simp only [h1, h1', ↓reduceIte, map_sub, map_mul, map_pow, substVar_varQ, hTa, hTb]; ring
    · simp only [h2, lt_irrefl, ↓reduceIte, map_sub, hTa, hTb]; ring
    · have h3' : ¬ f.1 a' < f.1 b' := not_lt.mpr (le_of_lt h3)
      simp only [h3, h3', ↓reduceIte, map_sub, map_mul, map_pow, substVar_varQ, hTa, hTb]; ring

private theorem substVar_altTermPoly_swap {n r : ℕ} {idx : WeightIdx n r} {u v : Fin r}
    (huv : u < v) (f : WeightAssign idx) :
    substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (altTermPoly (swapAssign u v f)) =
      -(substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (altTermPoly f)) := by
  let S : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hsite : substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v)
        (∏ j : Fin r, clearedSitePoly ((swapAssign u v f).1 j) j) =
      substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v)
        (∏ j : Fin r, clearedSitePoly (f.1 j) j) := by
    rw [map_prod, map_prod]
    conv_rhs => rw [← Equiv.prod_comp (Equiv.swap u v)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact (substVar_clearedSitePoly_swap (f.1 (Equiv.swap u v j)) j).symm
  rw [altTermPoly, altTermPoly, map_mul, map_mul, hsite,
    prod_fin_filter_eq_prod_pair (fun a b : Fin r ↦ a < b) (pairPoly (swapAssign u v f)),
    prod_fin_filter_eq_prod_pair (fun a b : Fin r ↦ a < b) (pairPoly f), ← mul_neg]
  congr 1
  let τ : Fin r × Fin r → Fin r × Fin r := fun p ↦
    let a' := Equiv.swap u v p.1
    let b' := Equiv.swap u v p.2
    if a' < b' then (a', b') else (b', a')
  have hτ_mem : ∀ p ∈ S, τ p ∈ S := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : Equiv.swap u v p.1 ≠ Equiv.swap u v p.2 :=
      fun h ↦ absurd ((Equiv.swap u v).injective h) (ne_of_lt hlt)
    dsimp only [τ]
    split_ifs with h1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h1) hne.symm⟩
  have hτ_invol : ∀ p ∈ S, τ (τ p) = p := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    dsimp only [τ]
    split_ifs with h1 h2 h3
    · simp
    · exfalso; simp only [Equiv.swap_apply_self, not_lt] at h2; exact absurd hlt (not_lt.mpr h2)
    · exfalso; simp only [Equiv.swap_apply_self] at h3; exact absurd (lt_trans hlt h3) (lt_irrefl _)
    · simp
  have hsign : ∀ p ∈ S,
      substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (pairPoly (swapAssign u v f) p.1 p.2) =
        (if Equiv.swap u v p.1 < Equiv.swap u v p.2 then (1 : MvPolynomial (WeightPolyVar n r) ℤ)
          else -1) *
        substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (pairPoly f (τ p).1 (τ p).2) := by
    intro p _
    rw [pairPoly_swap_other f]
    dsimp only [τ]
    split_ifs <;> ring
  rw [map_prod, map_prod, Finset.prod_congr rfl hsign, Finset.prod_mul_distrib]
  have hperm : (∏ p ∈ S, substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v)
        (pairPoly f (τ p).1 (τ p).2)) =
      ∏ p ∈ S, substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (pairPoly f p.1 p.2) :=
    Finset.prod_bij (fun p _ ↦ τ p) hτ_mem
      (fun p₁ hp₁ p₂ hp₂ h ↦ by rw [← hτ_invol p₁ hp₁, ← hτ_invol p₂ hp₂, h])
      (fun p hp ↦ ⟨τ p, hτ_mem p hp, hτ_invol p hp⟩) (fun _ _ ↦ rfl)
  rw [hperm]
  suffices hneg : (∏ p ∈ S, if Equiv.swap u v p.1 < Equiv.swap u v p.2
        then (1 : MvPolynomial (WeightPolyVar n r) ℤ) else -1) = -1 by
    rw [hneg]; ring
  have hflip_iff : ∀ p ∈ S, ¬ (Equiv.swap u v p.1 < Equiv.swap u v p.2) ↔
      p = (u, v) ∨ (p.1 = u ∧ u < p.2 ∧ p.2 < v) ∨ (p.2 = v ∧ u < p.1 ∧ p.1 < v) := by
    intro ⟨a, b⟩ hp
    have hab : a < b := (Finset.mem_filter.mp hp).2
    constructor
    · intro hnot
      by_cases hau : a = u
      · subst hau
        by_cases hbv : b = v
        · subst hbv; exact Or.inl rfl
        · rcases lt_or_gt_of_ne hbv with h1 | h2
          · exact Or.inr (Or.inl ⟨rfl, hab, h1⟩)
          · exfalso; apply hnot
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans huv h2))
              (ne_of_gt h2)]
            exact h2
      · by_cases hav : a = v
        · subst hav
          exfalso; apply hnot
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans huv hab))
            (ne_of_gt hab)]
          exact lt_trans huv hab
        · by_cases hbu : b = u
          · subst hbu
            exfalso; apply hnot
            rw [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_left]
            exact lt_trans hab huv
          · by_cases hbv : b = v
            · subst hbv
              rcases lt_or_gt_of_ne hau with h1 | h2
              · exfalso; apply hnot
                rw [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_right]
                exact h1
              · exact Or.inr (Or.inr ⟨rfl, h2, hab⟩)
            · exfalso; apply hnot
              rw [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_of_ne_of_ne hbu hbv]
              exact hab
    · rintro (h1 | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact not_lt.mpr (le_of_lt huv)
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt h1) (ne_of_lt h2)]
        exact not_lt.mpr (le_of_lt h2)
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt h1) (ne_of_lt h2)]
        exact not_lt.mpr (le_of_lt h1)
  have hcard : (S.filter fun p ↦ ¬ (Equiv.swap u v p.1 < Equiv.swap u v p.2)).card =
      2 * (Finset.univ.filter fun w : Fin r ↦ u < w ∧ w < v).card + 1 := by
    let M := Finset.univ.filter fun w : Fin r ↦ u < w ∧ w < v
    let A := M.image fun w ↦ (u, w)
    let B := M.image fun w ↦ (w, v)
    have hset : S.filter (fun p ↦ ¬ (Equiv.swap u v p.1 < Equiv.swap u v p.2)) =
        insert (u, v) (A ∪ B) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, M, A, B]
      constructor
      · intro ⟨hpS, hnot⟩
        rcases (hflip_iff p hpS).mp hnot with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨p.2, ⟨h2, h3⟩, Prod.ext h1.symm rfl⟩)
        · exact Or.inr (Or.inr ⟨p.1, ⟨h2, h3⟩, Prod.ext rfl h1.symm⟩)
      · rintro (rfl | ⟨w, ⟨hw1, hw2⟩, rfl⟩ | ⟨w, ⟨hw1, hw2⟩, rfl⟩)
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩,
            (hflip_iff (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)).mpr (Or.inl rfl)⟩
        · have hpS : (u, w) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩
          exact ⟨hpS, (hflip_iff (u, w) hpS).mpr (Or.inr (Or.inl ⟨rfl, hw1, hw2⟩))⟩
        · have hpS : (w, v) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩
          exact ⟨hpS, (hflip_iff (w, v) hpS).mpr (Or.inr (Or.inr ⟨rfl, hw1, hw2⟩))⟩
    have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun p hpA hpB ↦ by
      rcases Finset.mem_image.mp hpA with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp hpB with ⟨w₂, hw₂, heq⟩
      have h1 : u = w₂ := (Prod.mk.inj heq).1.symm
      exact absurd h1 (ne_of_lt (Finset.mem_filter.mp hw₂).2.1)
    have hnotmem : (u, v) ∉ A ∪ B := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hA | hB
      · rcases Finset.mem_image.mp hA with ⟨w, hw, heq⟩
        exact absurd (Prod.mk.inj heq).2 (ne_of_lt (Finset.mem_filter.mp hw).2.2)
      · rcases Finset.mem_image.mp hB with ⟨w, hw, heq⟩
        exact absurd (Prod.mk.inj heq).1 (ne_of_gt (Finset.mem_filter.mp hw).2.1)
    have hcardA : A.card = M.card :=
      Finset.card_image_of_injective M fun _ _ h ↦ (Prod.mk.inj h).2
    have hcardB : B.card = M.card :=
      Finset.card_image_of_injective M fun _ _ h ↦ (Prod.mk.inj h).1
    rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisjAB,
      hcardA, hcardB]
    dsimp only [M]; omega
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard,
    pow_add, pow_mul, pow_one]
  norm_num

private theorem substVar_altWeightPoly_eq_zero {n r : ℕ} (idx : WeightIdx n r)
    (u v : Fin r) (huv : u < v) :
    substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (altWeightPoly idx) = 0 := by
  rw [altWeightPoly, map_mul, map_sum]
  suffices hsum : ∑ f : WeightAssign idx,
      substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (altTermPoly f) = 0 by
    rw [hsum, mul_zero]
  have hneg : (∑ f : WeightAssign idx,
        substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (altTermPoly f)) =
      -(∑ f : WeightAssign idx,
        substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (altTermPoly f)) := by
    conv_lhs => rw [← Equiv.sum_comp (swapAssign u v)]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ substVar_altTermPoly_swap huv f
  have h2 : (2 : ℤ) • (∑ f : WeightAssign idx,
      substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (altTermPoly f)) = 0 := by
    rw [two_zsmul]; nth_rw 2 [hneg]; exact add_neg_cancel _
  have h2' : ((2 : ℤ) : MvPolynomial (WeightPolyVar n r) ℤ) * (∑ f : WeightAssign idx,
      substVar (Sum.inl u : WeightPolyVar n r) (Sum.inl v) (altTermPoly f)) = 0 := by
    simpa [zsmul_eq_mul] using h2
  exact (mul_eq_zero.mp h2').resolve_left (by norm_num)

private theorem eval₂_clearedSitePoly {n r : ℕ} (t : Fin r → ℂ) {z : Fin n → ℂ}
    (hz0 : ∀ m, z m ≠ 0) (μ : Fin n → ℂ) (q : ℂ) (i : Fin n) (j : Fin r) :
    MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (weightPolyVal t z μ q) (clearedSitePoly i j) =
      (∏ m : Fin n, z m) * weightSiteFactor μ i (t j) z := by
  have hsplit : (∏ m : Fin n, z m) =
      z i * (∏ i' ∈ Finset.univ.filter (fun i' ↦ i' < i), z i') *
        (∏ i'' ∈ Finset.univ.filter (fun i'' ↦ i < i''), z i'') := by
    let sLt := Finset.univ.filter (fun i' : Fin n ↦ i' < i)
    let sGt := Finset.univ.filter (fun i'' : Fin n ↦ i < i'')
    have hdisj : Disjoint sLt sGt :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr (le_of_lt h1) h2
    have hnotmem : i ∉ sLt ∪ sGt := by simp [sLt, sGt]
    have huniv : Finset.univ = insert i (sLt ∪ sGt) := by
      ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff, sLt, sGt]
      rcases lt_trichotomy m i with h1 | rfl | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h2)
    conv_lhs => rw [huniv, Finset.prod_insert hnotmem, Finset.prod_union hdisj, ← mul_assoc]
  rw [clearedSitePoly, weightSiteFactor_def, hsplit]
  simp only [map_mul, map_prod, map_sub, varT, varZ, varMu, MvPolynomial.eval₂Hom_X', weightPolyVal]
  have h1 : t j = z i * (t j / z i) := (mul_div_cancel₀ (t j) (hz0 i)).symm
  have h2 : (∏ i' ∈ Finset.univ.filter (fun i' ↦ i' < i), (z i' - μ i' * t j)) =
      (∏ i' ∈ Finset.univ.filter (fun i' ↦ i' < i), z i') *
        ∏ i' ∈ Finset.univ.filter (fun i' ↦ i' < i), (1 - μ i' * (t j / z i')) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i' _ ↦ by field_simp [hz0 i']
  have h3 : (∏ i'' ∈ Finset.univ.filter (fun i'' ↦ i < i''), (μ i'' * z i'' - t j)) =
      (∏ i'' ∈ Finset.univ.filter (fun i'' ↦ i < i''), z i'') *
        ∏ i'' ∈ Finset.univ.filter (fun i'' ↦ i < i''), (μ i'' - t j / z i'') := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i'' _ ↦ by field_simp [hz0 i'']
  rw [h2, h3]; nth_rw 1 [h1]
  ring

private theorem eval₂_altWeightPoly {n r : ℕ} (idx : WeightIdx n r) (q : ℂ) (μ : Fin n → ℂ)
    {t : Fin r → ℂ} {z : Fin n → ℂ} (ht0 : ∀ j, t j ≠ 0) (hinj : Function.Injective t)
    (hz0 : ∀ m, z m ≠ 0) :
    MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (weightPolyVal t z μ q) (altWeightPoly idx) =
      (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t b - t a)) *
        ((∏ m : Fin n, z m ^ r) * weightCoeffPart q μ idx t z) := by
  have hzr : (∏ m : Fin n, z m ^ r) = (∏ m : Fin n, z m) ^ r := by rw [Finset.prod_pow]
  rw [altWeightPoly, weightCoeffPart_def, hzr]
  simp only [map_mul, map_prod, map_pow, map_sum, varQ, MvPolynomial.eval₂Hom_X', weightPolyVal]
  have hfront : (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t b - t a)) *
        ((∏ m : Fin n, z m) ^ r * ((∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))) *
          ∑ f : WeightAssign idx, (∏ j : Fin r, weightSiteFactor μ (f.1 j) (t j) z) *
            ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
              (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b))) =
      (∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))) *
        ∑ f : WeightAssign idx,
          ((∏ m : Fin n, z m) ^ r * ∏ j : Fin r, weightSiteFactor μ (f.1 j) (t j) z) *
          ((∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t b - t a)) *
            ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
              (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ ↦ by ring
  rw [hfront]; congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [altTermPoly, map_mul, map_prod]
  congr 1
  · rw [show (∏ m : Fin n, z m) ^ r = ∏ _j : Fin r, (∏ m : Fin n, z m) by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ eval₂_clearedSitePoly t hz0 μ q (f.1 j) j
  · have hpair_prod :
        (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
          (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)) =
        ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b),
          (if f.1 a < f.1 b then (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)
            else if f.1 b < f.1 a then (1 - q ^ 2 * (t b / t a)) / (1 - t b / t a)
            else 1) := by
      let S : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 < p.2
      let T : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ f.1 p.1 < f.1 p.2
      have hL := prod_fin_filter_eq_prod_pair (fun a b : Fin r ↦ f.1 a < f.1 b)
        (fun a b ↦ (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b))
      have hR := prod_fin_filter_eq_prod_pair (fun a b : Fin r ↦ a < b)
        (fun a b ↦ if f.1 a < f.1 b then (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)
          else if f.1 b < f.1 a then (1 - q ^ 2 * (t b / t a)) / (1 - t b / t a) else 1)
      let S' : Finset (Fin r × Fin r) := S.filter fun p ↦ f.1 p.1 ≠ f.1 p.2
      have hRS' : (∏ p ∈ S, (if f.1 p.1 < f.1 p.2
            then (1 - q ^ 2 * (t p.1 / t p.2)) / (1 - t p.1 / t p.2)
            else if f.1 p.2 < f.1 p.1
            then (1 - q ^ 2 * (t p.2 / t p.1)) / (1 - t p.2 / t p.1)
            else 1)) =
          ∏ p ∈ S', (if f.1 p.1 < f.1 p.2
            then (1 - q ^ 2 * (t p.1 / t p.2)) / (1 - t p.1 / t p.2)
            else if f.1 p.2 < f.1 p.1
            then (1 - q ^ 2 * (t p.2 / t p.1)) / (1 - t p.2 / t p.1)
            else 1) := by
        symm
        refine Finset.prod_subset (Finset.filter_subset _ S) fun p hpS hpS' ↦ ?_
        have heq : f.1 p.1 = f.1 p.2 := by
          by_contra hne
          exact hpS' (Finset.mem_filter.mpr ⟨hpS, hne⟩)
        simp [heq]
      rw [hL, hR]; change ∏ p ∈ T, _ = ∏ p ∈ S, _; rw [hRS']
      refine Finset.prod_bij (fun p _ ↦ if p.1 < p.2 then p else (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        have hfp : f.1 p.1 < f.1 p.2 := (Finset.mem_filter.mp hp).2
        have hne : p.1 ≠ p.2 := fun h ↦ absurd (h ▸ hfp) (lt_irrefl _)
        by_cases hlt : p.1 < p.2
        · simp only [hlt, ↓reduceIte, S', S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ne_of_lt hfp
        · simp only [hlt, ↓reduceIte, S', S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, ne_of_gt hfp⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : f.1 p₁.1 < f.1 p₁.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : f.1 p₂.1 < f.1 p₂.2 := (Finset.mem_filter.mp hp₂).2
        by_cases hl1 : p₁.1 < p₁.2 <;> by_cases hl2 : p₂.1 < p₂.2
        · simpa [hl1, hl2] using heq
        · simp only [hl1, hl2, ↓reduceIte] at heq
          have ha : p₁.1 = p₂.2 := congrArg Prod.fst heq
          have hb : p₁.2 = p₂.1 := congrArg Prod.snd heq
          exact absurd (lt_trans (ha ▸ hb ▸ h1) h2) (lt_irrefl _)
        · simp only [hl1, hl2, ↓reduceIte] at heq
          have ha : p₁.2 = p₂.1 := congrArg Prod.fst heq
          have hb : p₁.1 = p₂.2 := congrArg Prod.snd heq
          exact absurd (lt_trans (ha ▸ hb ▸ h1) h2) (lt_irrefl _)
        · simp only [hl1, hl2, ↓reduceIte] at heq
          exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro p hp
        have hpS : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hne : f.1 p.1 ≠ f.1 p.2 := (Finset.mem_filter.mp hp).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp [hpS]⟩
        · refine ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
          have hnot : ¬ p.2 < p.1 := not_lt.mpr (le_of_lt hpS)
          simp [hnot]
      · intro p hp
        have hfp : f.1 p.1 < f.1 p.2 := (Finset.mem_filter.mp hp).2
        by_cases hlt : p.1 < p.2
        · simp [hlt, hfp]
        · have hnot : ¬ f.1 p.2 < f.1 p.1 := not_lt.mpr (le_of_lt hfp)
          simp [hlt, hnot, hfp]
    rw [hpair_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hab : a < b := (Finset.mem_filter.mp hb).2
    have htab : t b - t a ≠ 0 := sub_ne_zero.mpr (hinj.ne (ne_of_gt hab))
    have htba : t a - t b ≠ 0 := sub_ne_zero.mpr (hinj.ne (ne_of_lt hab))
    unfold pairPoly
    split_ifs with h1 h2
    · simp only [map_sub, map_mul, map_pow, varT, varQ, MvPolynomial.eval₂Hom_X', weightPolyVal]
      have hden : 1 - t a / t b ≠ 0 := by
        rw [one_sub_div (ht0 b)]; exact div_ne_zero htab (ht0 b)
      field_simp [ht0 b, hden]
    · simp only [map_sub, map_mul, map_pow, varT, varQ, MvPolynomial.eval₂Hom_X', weightPolyVal]
      have hden : 1 - t b / t a ≠ 0 := by
        rw [one_sub_div (ht0 a)]; exact div_ne_zero htba (ht0 a)
      field_simp [ht0 a, hden]; ring
    · simp only [map_sub, varT, MvPolynomial.eval₂Hom_X', weightPolyVal, mul_one]

/-- Section 5.3 polynomiality theorem (eq. `\eqref{poly}`, lines 1792–1799): after multiplying
`weightCoeffPart q μ idx t z` by `(∏ m, z m ^ r) = (z₁ ··· z_n)^r`, all denominators in `z` and
`1 - t_a / t_b` cancel, yielding the evaluation of an integer-coefficient multivariate polynomial
in `(t, z, μ, q)`. -/
theorem exists_mvPolynomial_weightCoeffPart {n r : ℕ} (idx : WeightIdx n r) :
    ∃ P : MvPolynomial (WeightPolyVar n r) ℤ,
      ∀ (q : ℂ) (μ z : Fin n → ℂ) (t : Fin r → ℂ),
        (∀ j, t j ≠ 0) → Function.Injective t → (∀ m, z m ≠ 0) →
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (weightPolyVal t z μ q) P =
          (∏ m : Fin n, z m ^ r) * weightCoeffPart q μ idx t z := by
  let S : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hL_lt : ∀ p ∈ S.toList, p.1 < p.2 := fun p hp ↦
    (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
  obtain ⟨P, hP⟩ := prod_pairs_dvd_of_substVar_eq_zero
    (Sum.inl : Fin r → WeightPolyVar n r) Sum.inl_injective
    (fun u v huv ↦ substVar_altWeightPoly_eq_zero idx u v huv) S.toList hL_lt
    (Finset.nodup_toList S)
  refine ⟨P, fun q μ z t ht0 hinj hz0 ↦ ?_⟩
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (weightPolyVal t z μ q)
  have hvand : ev (S.toList.map fun p ↦
        (MvPolynomial.X (Sum.inl p.2) - MvPolynomial.X (Sum.inl p.1) :
          MvPolynomial (WeightPolyVar n r) ℤ)).prod =
      ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t b - t a) := by
    have hlist : (S.toList.map fun p ↦
          (MvPolynomial.X (Sum.inl p.2) - MvPolynomial.X (Sum.inl p.1) :
            MvPolynomial (WeightPolyVar n r) ℤ)).prod =
        ∏ p ∈ S, (MvPolynomial.X (Sum.inl p.2) - MvPolynomial.X (Sum.inl p.1) :
          MvPolynomial (WeightPolyVar n r) ℤ) := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hlist, map_prod,
      prod_fin_filter_eq_prod_pair (fun a b : Fin r ↦ a < b) (fun a b ↦ t b - t a)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [map_sub, ev, MvPolynomial.eval₂Hom_X', weightPolyVal]
  have hvand_ne : (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), (t b - t a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Finset.prod_ne_zero_iff.mpr fun b hb ↦
      sub_ne_zero.mpr (hinj.ne (ne_of_gt (Finset.mem_filter.mp hb).2))
  have hev := congrArg ev hP
  rw [map_mul, hvand, eval₂_altWeightPoly idx q μ ht0 hinj hz0] at hev
  exact (mul_left_cancel₀ hvand_ne hev).symm

/-- Section 5.3 polynomiality theorem for the symmetrized weight function `weightCoeffSym`
(eq. `\eqref{poly}`): when `[r_i]_{q^2}! ≠ 0` for all `i`,
`(∏ m, z m ^ r) * weightCoeffSym q μ idx t z` equals the evaluation of an integer multivariate
polynomial in `(t, z, μ, q)`. -/
theorem exists_mvPolynomial_weightCoeffSym {n r : ℕ} (idx : WeightIdx n r) :
    ∃ P : MvPolynomial (WeightPolyVar n r) ℤ,
      ∀ (q : ℂ) (μ z : Fin n → ℂ) (t : Fin r → ℂ),
        (∀ j, t j ≠ 0) → Function.Injective t → (∀ m, z m ≠ 0) →
        (∀ i : Fin n, qFact (q ^ 2) (idx.1 i) ≠ 0) →
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (weightPolyVal t z μ q) P =
          (∏ m : Fin n, z m ^ r) * weightCoeffSym q μ idx t z := by
  obtain ⟨P, hP⟩ := exists_mvPolynomial_weightCoeffPart idx
  exact ⟨P, fun q μ z t ht0 hinj hz0 hqf ↦ by
    rw [weightCoeffSym_eq_weightCoeffPart q μ idx z ht0 hinj hqf]
    exact hP q μ z t ht0 hinj hz0⟩

end WeightPolyProof

end

end Papers.arxiv_2609_17742
