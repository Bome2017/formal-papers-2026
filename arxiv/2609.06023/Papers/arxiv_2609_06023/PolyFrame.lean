module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Ingrosso,
   "A Note on Additive Diameter", arXiv:2609.06023 (v1), https://arxiv.org/abs/2609.06023v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2609_06023.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Polynomial Frames and Cofinite Span-Invariance

This module develops the polynomial-curve and polynomial-determinant machinery underlying the
proof of Proposition 2.1 of Ernesto Ingrosso, "A Note on Additive
Diameter" (`arXiv:2609.06023v1`).

## Main declarations

* `IsPolyVecCurve`, `IsPolyEndCurve`, `homogSubst`, `eval_homogSubst`, `exists_homogVecCurve`:
  polynomial curves in $V$ and $\mathrm{End}_{\mathbb{C}}(V)$ and homogenized rational
  substitutions.
* `mem_span_zero_of_cofinite`: cofinite span-invariance principle for polynomial frames on
  $\mathbb{C}$.
* `exists_polyFrame_li_zero`: Gaussian `divX` column reduction producing a nondegenerate limit
  frame at $t = 0$ with unchanged nonzero fiber spans.
* `exists_ne_zero_iSup_groupTranslate_eq_top`: Zariski-openness of spanning of $V$ by $G$-translates
  along a polynomial frame.

## Source correspondence

* Section 2.4 (`grassmannBadLocus` closedness and Borel fixed-point infrastructure for
  `\label{prop:borelreduction}`): `IsPolyVecCurve`, `IsPolyEndCurve`,
  `mem_span_zero_of_cofinite`, `exists_polyFrame_li_zero`,
  `exists_ne_zero_iSup_groupTranslate_eq_top`.
-/

@[expose] public section

namespace Papers.arxiv_2609_06023

open Matrix Module

section PolyCurves

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A curve `f : ℂ → V` is polynomial if it is a finite `ℂ`-linear combination of fixed vectors in
`V` with `Polynomial ℂ` coefficients. -/
def IsPolyVecCurve (f : ℂ → V) : Prop :=
  ∃ (r : ℕ) (p : Fin r → Polynomial ℂ) (v : Fin r → V),
    ∀ t : ℂ, f t = ∑ i : Fin r, (p i).eval t • v i

/-- A curve `A : ℂ → Module.End ℂ V` of endomorphisms is polynomial if it is a finite `ℂ`-linear
combination of fixed endomorphisms with `Polynomial ℂ` coefficients. -/
def IsPolyEndCurve (A : ℂ → Module.End ℂ V) : Prop :=
  ∃ (r : ℕ) (p : Fin r → Polynomial ℂ) (T : Fin r → Module.End ℂ V),
    ∀ t : ℂ, A t = ∑ i : Fin r, (p i).eval t • T i

private lemma isPolyVecCurve_const (v₀ : V) : IsPolyVecCurve (fun _ : ℂ ↦ v₀) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ v₀, fun _ ↦ by simp⟩

private lemma isPolyVecCurve_zero : IsPolyVecCurve (fun _ : ℂ ↦ (0 : V)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun _ ↦ by simp⟩

private lemma poly_eval_sum {α : Type*} (s : Finset α) (f : α → Polynomial ℂ) (t : ℂ) :
    (∑ a ∈ s, f a).eval t = ∑ a ∈ s, (f a).eval t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma isPolyVecCurve_smul_const (c : ℂ) {f : ℂ → V} (hf : IsPolyVecCurve f) :
    IsPolyVecCurve (fun t ↦ c • f t) := by
  obtain ⟨r, p, v, hfv⟩ := hf
  refine ⟨r, p, fun i ↦ c • v i, fun t ↦ ?_⟩
  dsimp only
  rw [hfv t, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm]

private lemma isPolyVecCurve_add {f g : ℂ → V}
    (hf : IsPolyVecCurve f) (hg : IsPolyVecCurve g) :
    IsPolyVecCurve (fun t ↦ f t + g t) := by
  obtain ⟨r₁, p₁, v₁, hf₁⟩ := hf
  obtain ⟨r₂, p₂, v₂, hg₂⟩ := hg
  refine ⟨r₁ + r₂, Fin.append p₁ p₂, Fin.append v₁ v₂, fun t ↦ ?_⟩
  dsimp only
  rw [hf₁ t, hg₂ t, Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

private lemma isPolyVecCurve_finset_sum {α : Type*} (s : Finset α) (f : α → ℂ → V)
    (hf : ∀ a ∈ s, IsPolyVecCurve (f a)) :
    IsPolyVecCurve (fun t ↦ ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isPolyVecCurve_zero (V := V))
  | insert a s ha ih =>
    have h1 : IsPolyVecCurve (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : IsPolyVecCurve (fun t ↦ ∑ b ∈ s, f b t) :=
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    obtain ⟨r, p, v, hadd_eq⟩ := isPolyVecCurve_add h1 h2
    refine ⟨r, p, v, fun t ↦ ?_⟩
    dsimp only
    rw [Finset.sum_insert ha]
    exact hadd_eq t

theorem isPolyVecCurve_map {W : Type*} [AddCommGroup W] [Module ℂ W]
    (L : V →ₗ[ℂ] W) {f : ℂ → V} (hf : IsPolyVecCurve f) :
    IsPolyVecCurve (fun t ↦ L (f t)) := by
  obtain ⟨r, p, v, hfv⟩ := hf
  refine ⟨r, p, fun i ↦ L (v i), fun t ↦ ?_⟩
  dsimp only
  rw [hfv t, map_sum]
  simp only [map_smul]

theorem isPolyVecCurve_end_apply {A : ℂ → Module.End ℂ V}
    (hA : IsPolyEndCurve A) (x : V) :
    IsPolyVecCurve (fun t ↦ A t x) := by
  obtain ⟨r, p, T, hAT⟩ := hA
  refine ⟨r, p, fun i ↦ T i x, fun t ↦ ?_⟩
  dsimp only
  rw [hAT t, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

private lemma exists_poly_linearForm (L : V →ₗ[ℂ] ℂ) {f : ℂ → V} (hf : IsPolyVecCurve f) :
    ∃ q : Polynomial ℂ, ∀ t : ℂ, q.eval t = L (f t) := by
  obtain ⟨r, p, v, hfv⟩ := hf
  refine ⟨∑ i : Fin r, Polynomial.C (L (v i)) * p i, fun t ↦ ?_⟩
  rw [hfv t, map_sum, poly_eval_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private lemma exists_divX_of_zero {f : ℂ → V} (hf : IsPolyVecCurve f) (h0 : f 0 = 0) :
    ∃ g : ℂ → V, IsPolyVecCurve g ∧ ∀ t : ℂ, t • g t = f t := by
  obtain ⟨r, p, v, hfv⟩ := hf
  let g : ℂ → V := fun t ↦ ∑ i : Fin r, (Polynomial.divX (p i)).eval t • v i
  refine ⟨g, ⟨r, fun i ↦ Polynomial.divX (p i), v, fun _ ↦ rfl⟩, fun t ↦ ?_⟩
  dsimp only [g]
  rw [Finset.smul_sum]
  have hsum0 : ∑ i : Fin r, (p i).coeff 0 • v i = 0 := by
    have hf0 := hfv 0
    rw [h0] at hf0
    simp_rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hf0.symm
  have hterm : ∀ i : Fin r,
      t • ((Polynomial.divX (p i)).eval t • v i) + (p i).coeff 0 • v i = (p i).eval t • v i := by
    intro i
    rw [smul_smul, ← add_smul]
    congr 1
    have hdiv := congrArg (Polynomial.eval t) (Polynomial.X_mul_divX_add (p i))
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hdiv
    exact hdiv
  calc
    (∑ i : Fin r, t • ((Polynomial.divX (p i)).eval t • v i))
        = (∑ i : Fin r, t • ((Polynomial.divX (p i)).eval t • v i)) +
            ∑ i : Fin r, (p i).coeff 0 • v i := by rw [hsum0, add_zero]
    _ = ∑ i : Fin r, (t • ((Polynomial.divX (p i)).eval t • v i) + (p i).coeff 0 • v i) :=
          Finset.sum_add_distrib.symm
    _ = ∑ i : Fin r, (p i).eval t • v i := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = f t := (hfv t).symm

/-- Homogenized polynomial substitution `∑_{k ≤ D} coeff_k(p) u^k w^{D - k}`, evaluating to
`w(t)^D p(u(t) / w(t))` whenever `deg p ≤ D` and `w(t) ≠ 0`. -/
noncomputable def homogSubst (D : ℕ) (u w p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (D + 1), Polynomial.C (p.coeff k) * u ^ k * w ^ (D - k)

theorem eval_homogSubst {D : ℕ} {u w p : Polynomial ℂ} (hp : p.natDegree ≤ D)
    {t : ℂ} (hw : w.eval t ≠ 0) :
    (homogSubst D u w p).eval t = (w.eval t) ^ D * p.eval (u.eval t / w.eval t) := by
  have hp_eq := Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  conv_rhs => rw [hp_eq]
  rw [homogSubst, poly_eval_sum, poly_eval_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hD_split : D = k + (D - k) := (Nat.add_sub_of_le hk_le).symm
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hpow : (w.eval t) ^ D = (w.eval t) ^ k * (w.eval t) ^ (D - k) := by
    conv_lhs => rw [hD_split]
    exact pow_add (w.eval t) k (D - k)
  have hcancel : (u.eval t / w.eval t) ^ k * (w.eval t) ^ k = (u.eval t) ^ k := by
    rw [← mul_pow, div_mul_cancel₀ _ hw]
  calc
    p.coeff k * (u.eval t) ^ k * (w.eval t) ^ (D - k)
        = p.coeff k * ((u.eval t / w.eval t) ^ k * (w.eval t) ^ k) * (w.eval t) ^ (D - k) := by
          rw [hcancel]
    _ = (w.eval t) ^ D * (p.coeff k * (u.eval t / w.eval t) ^ k) := by
          rw [hpow]
          ring

theorem exists_homogVecCurve {d : ℕ} {Q : Fin d → ℂ → V}
    (hQ : ∀ j : Fin d, IsPolyVecCurve (Q j)) (u w : Polynomial ℂ) :
    ∃ (D : ℕ) (R : Fin d → ℂ → V),
      (∀ j : Fin d, IsPolyVecCurve (R j)) ∧
      ∀ (j : Fin d) (t : ℂ), w.eval t ≠ 0 →
        R j t = ((w.eval t) ^ D) • Q j (u.eval t / w.eval t) := by
  choose r p v hpv using hQ
  let D_of (j : Fin d) : ℕ := Finset.univ.sup fun i : Fin (r j) ↦ (p j i).natDegree
  let D : ℕ := Finset.univ.sup D_of
  let R (j : Fin d) (t : ℂ) : V :=
    ∑ i : Fin (r j), (homogSubst D u w (p j i)).eval t • v j i
  refine ⟨D, R, fun j ↦ ⟨r j, fun i ↦ homogSubst D u w (p j i), v j, fun _ ↦ rfl⟩, ?_⟩
  intro j t hw
  dsimp only [R]
  rw [hpv j (u.eval t / w.eval t), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdeg : (p j i).natDegree ≤ D :=
    le_trans (Finset.le_sup (f := fun k : Fin (r j) ↦ (p j k).natDegree) (Finset.mem_univ i))
      (Finset.le_sup (f := D_of) (Finset.mem_univ j))
  rw [eval_homogSubst hdeg hw, mul_smul]

private lemma exists_eval_ne_zero_notMem (S : Finset ℂ) {Δ : Polynomial ℂ} (hΔ : Δ ≠ 0) :
    ∃ t : ℂ, t ∉ S ∧ Δ.eval t ≠ 0 := by
  classical
  let bad : Finset ℂ := S ∪ Δ.roots.toFinset
  have hbad_card : bad.card ≤ S.card + Δ.natDegree := by
    calc
      bad.card ≤ S.card + Δ.roots.toFinset.card := Finset.card_union_le S Δ.roots.toFinset
      _ ≤ S.card + Multiset.card Δ.roots :=
            Nat.add_le_add_left (Multiset.toFinset_card_le Δ.roots) S.card
      _ ≤ S.card + Δ.natDegree := Nat.add_le_add_left (Polynomial.card_roots' Δ) S.card
  let cand : Finset ℂ := (Finset.range (S.card + Δ.natDegree + 1)).image fun m : ℕ ↦ (m : ℂ)
  have hcand_card : cand.card = S.card + Δ.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hlt : bad.card < cand.card := by omega
  obtain ⟨t, htcand, htbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [bad, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hΔ,
    Polynomial.IsRoot.def, not_or] at htbad
  exact ⟨t, htbad.1, htbad.2⟩

end PolyCurves

section PolyFrameDeterminants

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
private lemma linearIndependent_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℂ V) {w : ι → V}
    (hdet : (Matrix.of fun b a : ι ↦ e.repr (w a) b).det ≠ 0) :
    LinearIndependent ℂ w := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a₀
  let M : Matrix ι ι ℂ := Matrix.of fun b a : ι ↦ e.repr (w a) b
  let C : Matrix ι Unit ℂ := fun a _ ↦ c a
  have hmul0 : M * C = 0 := by
    ext b _
    let lb : V →ₗ[ℂ] ℂ := (Finsupp.lapply b).comp e.repr.toLinearMap
    have hcoord : lb (∑ a : ι, c a • w a) = 0 := by
      rw [hc, map_zero]
    rw [map_sum] at hcoord
    simp only [lb, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
      map_smul, smul_eq_mul] at hcoord
    rw [Matrix.mul_apply]
    simpa [M, C, mul_comm] using hcoord
  have hadj : (M.adjugate * M) * C = 0 := by
    rw [Matrix.mul_assoc, hmul0, Matrix.mul_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at hadj
  have hca : M.det * c a₀ = 0 := congrFun (congrFun hadj a₀) ()
  exact (mul_eq_zero.mp hca).resolve_left hdet

omit [FiniteDimensional ℂ V] in
private lemma exists_polyMat_of_cols {ι : Type*}
    (e : Module.Basis ι ℂ V) {col : ι → ℂ → V} (hcol : ∀ a : ι, IsPolyVecCurve (col a)) :
    ∃ A : Matrix ι ι (Polynomial ℂ),
      ∀ (t : ℂ) (b a : ι), (A b a).eval t = e.repr (col a t) b := by
  have hentry : ∀ b a : ι, ∃ q : Polynomial ℂ, ∀ t : ℂ, q.eval t = e.repr (col a t) b :=
    fun b a ↦ exists_poly_linearForm ((Finsupp.lapply b).comp e.repr.toLinearMap) (hcol a)
  choose q hq using hentry
  exact ⟨fun b a ↦ q b a, fun t b a ↦ hq b a t⟩

omit [FiniteDimensional ℂ V] in
private lemma eval_polyMat_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial ℂ)) (t : ℂ) :
    A.det.eval t = (Matrix.of fun b a : ι ↦ (A b a).eval t).det := by
  have h := RingHom.map_det (Polynomial.evalRingHom t) A
  have hmat : (Polynomial.evalRingHom t).mapMatrix A =
      Matrix.of fun b a : ι ↦ (A b a).eval t := by
    ext b a
    rfl
  rw [hmat] at h
  simpa [Polynomial.coe_evalRingHom] using h

/-- **Master cofinite span-invariance lemma**: if `R : Fin d → ℂ → V` and `g : ℂ → V` are
polynomial curves such that `R · 0` is linearly independent and `g t ∈ span (range (R · t))` for
all `t` outside a finite set `S : Finset ℂ`, then `g 0 ∈ span (range (R · 0))`. -/
theorem mem_span_zero_of_cofinite {d : ℕ} {R : Fin d → ℂ → V} {g : ℂ → V}
    (hR : ∀ j : Fin d, IsPolyVecCurve (R j)) (hg : IsPolyVecCurve g)
    (hR0 : LinearIndependent ℂ (fun j : Fin d ↦ R j 0))
    (S : Finset ℂ)
    (hmem : ∀ t : ℂ, t ∉ S → g t ∈ Submodule.span ℂ (Set.range fun j : Fin d ↦ R j t)) :
    g 0 ∈ Submodule.span ℂ (Set.range fun j : Fin d ↦ R j 0) := by
  classical
  by_contra hg0
  let R' : Fin (d + 1) → ℂ → V := Fin.cons g R
  have hR' : ∀ k : Fin (d + 1), IsPolyVecCurve (R' k) := by
    intro k
    refine Fin.cases ?_ (fun j ↦ hR j) k
    exact hg
  let w₀ : Fin (d + 1) → V := fun k ↦ R' k 0
  have hw₀_eq : w₀ = Fin.cons (g 0) (fun j : Fin d ↦ R j 0) := by
    ext k
    refine Fin.cases rfl (fun _ ↦ rfl) k
  have hw₀_li : LinearIndependent ℂ w₀ := by
    rw [hw₀_eq]
    exact hR0.finCons hg0
  have hs_lin : LinearIndepOn ℂ id (Set.range w₀) :=
    (linearIndepOn_id_range_iff hw₀_li.injective).mpr hw₀_li
  let ι : Type _ := hs_lin.extend (Set.subset_univ _)
  let e : Module.Basis ι ℂ V := Module.Basis.extend hs_lin
  have hι_fin : Finite ι := (FiniteDimensional.fintypeBasisIndex e).finite
  obtain ⟨_⟩ := nonempty_fintype ι
  let emb : Fin (d + 1) ↪ ι :=
    { toFun := fun k ↦ ⟨w₀ k, hs_lin.subset_extend (Set.subset_univ _) ⟨k, rfl⟩⟩
      inj' := fun k₁ k₂ hk ↦ hw₀_li.injective (congrArg Subtype.val hk) }
  have he_emb : ∀ k : Fin (d + 1), e (emb k) = w₀ k := fun k ↦
    Module.Basis.extend_apply_self hs_lin (emb k)
  let col (a : ι) (t : ℂ) : V := if h : ∃ k : Fin (d + 1), emb k = a then R' h.choose t else e a
  have hcol : ∀ a : ι, IsPolyVecCurve (col a) := by
    intro a
    dsimp only [col]
    split_ifs with h
    · exact hR' h.choose
    · exact isPolyVecCurve_const (e a)
  obtain ⟨A, hA⟩ := exists_polyMat_of_cols e hcol
  have hA0_det : A.det.eval 0 = 1 := by
    rw [eval_polyMat_det]
    have hone : (Matrix.of fun b a : ι ↦ (A b a).eval 0) = 1 := by
      ext b a
      rw [Matrix.of_apply, hA 0 b a]
      have hvec : col a 0 = e a := by
        dsimp only [col]
        split_ifs with h
        · change w₀ h.choose = e a
          rw [← he_emb h.choose, h.choose_spec]
        · rfl
      rw [hvec, Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
      by_cases hba : b = a
      · subst hba
        simp
      · simp [hba, Ne.symm hba]
    rw [hone, Matrix.det_one]
  have hΔ_ne : A.det ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hA0_det
    exact zero_ne_one hA0_det
  obtain ⟨t, htS, ht_det⟩ := exists_eval_ne_zero_notMem S hΔ_ne
  rw [eval_polyMat_det] at ht_det
  let wt : ι → V := fun a ↦ col a t
  have hM_eq : (Matrix.of fun b a : ι ↦ (A b a).eval t) =
      Matrix.of fun b a : ι ↦ e.repr (wt a) b := by
    ext b a
    exact hA t b a
  rw [hM_eq] at ht_det
  have hwt_li : LinearIndependent ℂ wt := linearIndependent_of_det_ne_zero e ht_det
  have hcomp_li : LinearIndependent ℂ (wt ∘ emb) := hwt_li.comp emb emb.injective
  have hcomp_eq : wt ∘ emb = Fin.cons (g t) (fun j : Fin d ↦ R j t) := by
    ext k
    have hex : ∃ m : Fin (d + 1), emb m = emb k := ⟨k, rfl⟩
    have hch : hex.choose = k := emb.injective hex.choose_spec
    have hval : wt (emb k) = R' k t := by
      dsimp only [wt, col]
      simp only [hex, ↓reduceDIte, hch]
    change wt (emb k) = (Fin.cons (g t) (fun j : Fin d ↦ R j t) : Fin (d + 1) → V) k
    rw [hval]
    refine Fin.cases rfl (fun _ ↦ rfl) k
  rw [hcomp_eq, linearIndependent_finCons] at hcomp_li
  exact hcomp_li.2 (hmem t htS)

omit [FiniteDimensional ℂ V] in
private lemma span_range_eq_of_divX_step {d : ℕ} (P : Fin d → ℂ → V) (j₀ : Fin d)
    (c : Fin d → ℂ) (hc₀ : c j₀ = 1) (q : ℂ → V)
    (hq : ∀ t : ℂ, t • q t = ∑ j : Fin d, c j • P j t)
    {t : ℂ} (ht : t ≠ 0) :
    let P' : Fin d → ℂ → V := Function.update P j₀ q
    Submodule.span ℂ (Set.range fun j : Fin d ↦ P' j t) =
      Submodule.span ℂ (Set.range fun j : Fin d ↦ P j t) := by
  classical
  intro P'
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    by_cases hj : j = j₀
    · subst hj
      simp only [P', Function.update_self]
      have hqt : q t = t⁻¹ • ∑ i : Fin d, c i • P i t := by
        rw [← hq t, smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [hqt]
      refine Submodule.smul_mem _ t⁻¹ (Submodule.sum_mem _ fun i _ ↦ ?_)
      exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
    · simp only [P', Function.update_of_ne hj]
      exact Submodule.subset_span ⟨j, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    by_cases hj : j = j₀
    · subst hj
      have hsum_rest :
          ∑ i ∈ Finset.univ.erase j, c i • P i t ∈
            Submodule.span ℂ (Set.range fun i : Fin d ↦ P' i t) := by
        refine Submodule.sum_mem _ fun i hi ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        have hPi : P i t = P' i t := by simp [P', hij]
        rw [hPi]
        exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
      have hqj_mem : t • q t ∈ Submodule.span ℂ (Set.range fun i : Fin d ↦ P' i t) := by
        have hPj : P' j t = q t := by simp [P']
        rw [← hPj]
        exact Submodule.smul_mem _ t (Submodule.subset_span ⟨j, rfl⟩)
      have heq_j : P j t = t • q t - ∑ i ∈ Finset.univ.erase j, c i • P i t := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin d ↦ c i • P i t)
          (Finset.mem_univ j)
        rw [hc₀, one_smul, ← hq t] at hsplit
        exact eq_sub_of_add_eq hsplit
      rw [heq_j]
      exact Submodule.sub_mem _ hqj_mem hsum_rest
    · have hPj : P j t = P' j t := by simp [P', hj]
      rw [hPj]
      exact Submodule.subset_span ⟨j, rfl⟩

/-- **Gaussian `divX` column reduction**: given a polynomial frame `P : Fin d → ℂ → V` linearly
independent at `t = 1`, there exists a polynomial frame `Q : Fin d → ℂ → V` linearly independent
at `t = 0` having the same `ℂ`-span as `P` for every `t ≠ 0`. -/
theorem exists_polyFrame_li_zero {d : ℕ} {P : Fin d → ℂ → V}
    (hP : ∀ j : Fin d, IsPolyVecCurve (P j))
    (hP1 : LinearIndependent ℂ (fun j : Fin d ↦ P j 1)) :
    ∃ Q : Fin d → ℂ → V,
      (∀ j : Fin d, IsPolyVecCurve (Q j)) ∧
      LinearIndependent ℂ (fun j : Fin d ↦ Q j 0) ∧
      ∀ t : ℂ, t ≠ 0 →
        Submodule.span ℂ (Set.range fun j : Fin d ↦ Q j t) =
          Submodule.span ℂ (Set.range fun j : Fin d ↦ P j t) := by
  classical
  let w₁ : Fin d → V := fun j ↦ P j 1
  have hs_lin : LinearIndepOn ℂ id (Set.range w₁) :=
    (linearIndepOn_id_range_iff hP1.injective).mpr hP1
  let ι : Type _ := hs_lin.extend (Set.subset_univ _)
  let e : Module.Basis ι ℂ V := Module.Basis.extend hs_lin
  have hι_fin : Finite ι := (FiniteDimensional.fintypeBasisIndex e).finite
  obtain ⟨_⟩ := nonempty_fintype ι
  let emb : Fin d ↪ ι :=
    { toFun := fun j ↦ ⟨w₁ j, hs_lin.subset_extend (Set.subset_univ _) ⟨j, rfl⟩⟩
      inj' := fun j₁ j₂ hj ↦ hP1.injective (congrArg Subtype.val hj) }
  have he_emb : ∀ j : Fin d, e (emb j) = P j 1 := fun j ↦
    Module.Basis.extend_apply_self hs_lin (emb j)
  let col₀ (a : ι) (t : ℂ) : V := if h : ∃ k : Fin d, emb k = a then P h.choose t else e a
  have hcol₀ : ∀ a : ι, IsPolyVecCurve (col₀ a) := by
    intro a
    dsimp only [col₀]
    split_ifs with h
    · exact hP h.choose
    · exact isPolyVecCurve_const (e a)
  obtain ⟨A₀, hA₀⟩ := exists_polyMat_of_cols e hcol₀
  have hA₀_det1 : A₀.det.eval 1 = 1 := by
    rw [eval_polyMat_det]
    have hone : (Matrix.of fun b a : ι ↦ (A₀ b a).eval 1) = 1 := by
      ext b a
      rw [Matrix.of_apply, hA₀ 1 b a]
      have hvec : col₀ a 1 = e a := by
        dsimp only [col₀]
        split_ifs with h
        · rw [← he_emb h.choose, h.choose_spec]
        · rfl
      rw [hvec, Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
      by_cases hba : b = a
      · subst hba
        simp
      · simp [hba, Ne.symm hba]
    rw [hone, Matrix.det_one]
  have hA₀_ne : A₀.det ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hA₀_det1
    exact zero_ne_one hA₀_det1
  have hind : ∀ (N : ℕ) (Pcur : Fin d → ℂ → V) (A : Matrix ι ι (Polynomial ℂ)),
      (∀ j : Fin d, IsPolyVecCurve (Pcur j)) →
      (∀ (t : ℂ) (b a : ι),
        (A b a).eval t =
          e.repr (if h : ∃ k : Fin d, emb k = a then Pcur h.choose t else e a) b) →
      A.det ≠ 0 →
      A.det.natDegree ≤ N →
      ∃ Q : Fin d → ℂ → V,
        (∀ j : Fin d, IsPolyVecCurve (Q j)) ∧
        LinearIndependent ℂ (fun j : Fin d ↦ Q j 0) ∧
        ∀ t : ℂ, t ≠ 0 →
          Submodule.span ℂ (Set.range fun j : Fin d ↦ Q j t) =
            Submodule.span ℂ (Set.range fun j : Fin d ↦ Pcur j t) := by
    intro N
    induction N with
    | zero =>
      intro Pcur A hPcur hA hAdet hdeg
      by_cases hli0 : LinearIndependent ℂ (fun j : Fin d ↦ Pcur j 0)
      · exact ⟨Pcur, hPcur, hli0, fun _ _ ↦ rfl⟩
      · rw [Fintype.linearIndependent_iff] at hli0
        push Not at hli0
        obtain ⟨c, hc0, j₀, hcj₀⟩ := hli0
        let c' : Fin d → ℂ := fun j ↦ (c j₀)⁻¹ * c j
        have hc'j₀ : c' j₀ = 1 := inv_mul_cancel₀ hcj₀
        have hc'0 : ∑ j : Fin d, c' j • Pcur j 0 = 0 := by
          simp only [c', mul_smul, ← Finset.smul_sum, hc0, smul_zero]
        have hcomb_poly : IsPolyVecCurve (fun t ↦ ∑ j : Fin d, c' j • Pcur j t) :=
          isPolyVecCurve_finset_sum Finset.univ _ fun j _ ↦
            isPolyVecCurve_smul_const (c' j) (hPcur j)
        obtain ⟨q, hq_poly, hq_eq⟩ := exists_divX_of_zero hcomb_poly hc'0
        let qcol : ι → Polynomial ℂ := fun b ↦
          Polynomial.divX (∑ j : Fin d, Polynomial.C (c' j) * A b (emb j))
        let cfull : ι → Polynomial ℂ := fun a ↦
          if h : ∃ k : Fin d, emb k = a then Polynomial.C (c' h.choose) else 0
        have hcfull_j₀ : cfull (emb j₀) = 1 := by
          have hex : ∃ k : Fin d, emb k = emb j₀ := ⟨j₀, rfl⟩
          have hch : hex.choose = j₀ := emb.injective hex.choose_spec
          dsimp only [cfull]
          simp only [hex, ↓reduceDIte, hch, hc'j₀, Polynomial.C_1]
        have hsum_col : (fun b : ι ↦ ∑ a : ι, cfull a • A b a) =
            (Polynomial.X : Polynomial ℂ) • qcol := by
          funext b
          have hsum_eq : ∑ a : ι, cfull a • A b a =
              ∑ j : Fin d, Polynomial.C (c' j) * A b (emb j) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
            · rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hex : ∃ k : Fin d, emb k = emb j := ⟨j, rfl⟩
              have hch : hex.choose = j := emb.injective hex.choose_spec
              dsimp only [cfull]
              simp only [hex, ↓reduceDIte, hch, smul_eq_mul]
            · intro a _ ha
              have hnot : ¬ ∃ k : Fin d, emb k = a := by
                rintro ⟨k, rfl⟩
                exact ha (Finset.mem_map_of_mem emb (Finset.mem_univ k))
              dsimp only [cfull]
              simp only [hnot, ↓reduceDIte, zero_smul]
          rw [hsum_eq]
          let s_b : Polynomial ℂ := ∑ j : Fin d, Polynomial.C (c' j) * A b (emb j)
          have hs0 : s_b.coeff 0 = 0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero]
            dsimp only [s_b]
            rw [poly_eval_sum]
            simp only [Polynomial.eval_mul, Polynomial.eval_C]
            have h1 : ∀ j : Fin d, (A b (emb j)).eval 0 = e.repr (Pcur j 0) b := by
              intro j
              rw [hA 0 b (emb j)]
              have hex : ∃ k : Fin d, emb k = emb j := ⟨j, rfl⟩
              have hch : hex.choose = j := emb.injective hex.choose_spec
              simp only [hex, ↓reduceDIte, hch]
            simp_rw [h1]
            let lb : V →ₗ[ℂ] ℂ := (Finsupp.lapply b).comp e.repr.toLinearMap
            have hlb0 : lb (∑ j : Fin d, c' j • Pcur j 0) = 0 := by rw [hc'0, map_zero]
            rw [map_sum] at hlb0
            simpa [lb] using hlb0
          have hdiv := Polynomial.X_mul_divX_add s_b
          rw [hs0, Polynomial.C_0, add_zero] at hdiv
          exact hdiv.symm
        have hdet_rel : Polynomial.X * (A.updateCol (emb j₀) qcol).det = A.det := by
          rw [← Matrix.det_updateCol_smul, ← hsum_col, Matrix.det_updateCol_sum, hcfull_j₀,
            one_smul]
        have hqdet_ne : (A.updateCol (emb j₀) qcol).det ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hdet_rel
          exact hAdet hdet_rel.symm
        have hdeg_pos : 1 ≤ A.det.natDegree := by
          rw [← hdet_rel, Polynomial.natDegree_mul Polynomial.X_ne_zero hqdet_ne,
            Polynomial.natDegree_X]
          omega
        omega
    | succ N ih =>
      intro Pcur A hPcur hA hAdet hdeg
      by_cases hli0 : LinearIndependent ℂ (fun j : Fin d ↦ Pcur j 0)
      · exact ⟨Pcur, hPcur, hli0, fun _ _ ↦ rfl⟩
      · rw [Fintype.linearIndependent_iff] at hli0
        push Not at hli0
        obtain ⟨c, hc0, j₀, hcj₀⟩ := hli0
        let c' : Fin d → ℂ := fun j ↦ (c j₀)⁻¹ * c j
        have hc'j₀ : c' j₀ = 1 := inv_mul_cancel₀ hcj₀
        have hc'0 : ∑ j : Fin d, c' j • Pcur j 0 = 0 := by
          simp only [c', mul_smul, ← Finset.smul_sum, hc0, smul_zero]
        have hcomb_poly : IsPolyVecCurve (fun t ↦ ∑ j : Fin d, c' j • Pcur j t) :=
          isPolyVecCurve_finset_sum Finset.univ _ fun j _ ↦
            isPolyVecCurve_smul_const (c' j) (hPcur j)
        obtain ⟨q, hq_poly, hq_eq⟩ := exists_divX_of_zero hcomb_poly hc'0
        let Pnext : Fin d → ℂ → V := Function.update Pcur j₀ q
        have hPnext : ∀ j : Fin d, IsPolyVecCurve (Pnext j) := by
          intro j
          by_cases hj : j = j₀
          · subst hj
            simpa [Pnext] using hq_poly
          · simpa [Pnext, hj] using hPcur j
        let qcol : ι → Polynomial ℂ := fun b ↦
          Polynomial.divX (∑ j : Fin d, Polynomial.C (c' j) * A b (emb j))
        let Anext : Matrix ι ι (Polynomial ℂ) := A.updateCol (emb j₀) qcol
        let cfull : ι → Polynomial ℂ := fun a ↦
          if h : ∃ k : Fin d, emb k = a then Polynomial.C (c' h.choose) else 0
        have hcfull_j₀ : cfull (emb j₀) = 1 := by
          have hex : ∃ k : Fin d, emb k = emb j₀ := ⟨j₀, rfl⟩
          have hch : hex.choose = j₀ := emb.injective hex.choose_spec
          dsimp only [cfull]
          simp only [hex, ↓reduceDIte, hch, hc'j₀, Polynomial.C_1]
        have hsum_col : (fun b : ι ↦ ∑ a : ι, cfull a • A b a) =
            (Polynomial.X : Polynomial ℂ) • qcol := by
          funext b
          have hsum_eq : ∑ a : ι, cfull a • A b a =
              ∑ j : Fin d, Polynomial.C (c' j) * A b (emb j) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
            · rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hex : ∃ k : Fin d, emb k = emb j := ⟨j, rfl⟩
              have hch : hex.choose = j := emb.injective hex.choose_spec
              dsimp only [cfull]
              simp only [hex, ↓reduceDIte, hch, smul_eq_mul]
            · intro a _ ha
              have hnot : ¬ ∃ k : Fin d, emb k = a := by
                rintro ⟨k, rfl⟩
                exact ha (Finset.mem_map_of_mem emb (Finset.mem_univ k))
              dsimp only [cfull]
              simp only [hnot, ↓reduceDIte, zero_smul]
          rw [hsum_eq]
          let s_b : Polynomial ℂ := ∑ j : Fin d, Polynomial.C (c' j) * A b (emb j)
          have hs0 : s_b.coeff 0 = 0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero]
            dsimp only [s_b]
            rw [poly_eval_sum]
            simp only [Polynomial.eval_mul, Polynomial.eval_C]
            have h1 : ∀ j : Fin d, (A b (emb j)).eval 0 = e.repr (Pcur j 0) b := by
              intro j
              rw [hA 0 b (emb j)]
              have hex : ∃ k : Fin d, emb k = emb j := ⟨j, rfl⟩
              have hch : hex.choose = j := emb.injective hex.choose_spec
              simp only [hex, ↓reduceDIte, hch]
            simp_rw [h1]
            let lb : V →ₗ[ℂ] ℂ := (Finsupp.lapply b).comp e.repr.toLinearMap
            have hlb0 : lb (∑ j : Fin d, c' j • Pcur j 0) = 0 := by rw [hc'0, map_zero]
            rw [map_sum] at hlb0
            simpa [lb] using hlb0
          have hdiv := Polynomial.X_mul_divX_add s_b
          rw [hs0, Polynomial.C_0, add_zero] at hdiv
          exact hdiv.symm
        have hAnext_eval : ∀ (t : ℂ) (b a : ι),
            (Anext b a).eval t =
              e.repr (if h : ∃ k : Fin d, emb k = a then Pnext h.choose t else e a) b := by
          intro t b a
          by_cases ha : a = emb j₀
          · subst ha
            have hex : ∃ k : Fin d, emb k = emb j₀ := ⟨j₀, rfl⟩
            have hch : hex.choose = j₀ := emb.injective hex.choose_spec
            have hcol_eq : Anext b (emb j₀) = qcol b := by simp [Anext]
            rw [hcol_eq]
            simp only [hex, ↓reduceDIte, hch, Pnext, Function.update_self]
            let p_diff : Polynomial ℂ :=
              qcol b - (let lb : V →ₗ[ℂ] ℂ := (Finsupp.lapply b).comp e.repr.toLinearMap
                (exists_poly_linearForm lb hq_poly).choose)
            have hp_mul0 : Polynomial.X * p_diff = 0 := by
              ext m
              by_contra! hm_ne
              have hne_poly : Polynomial.X * p_diff ≠ 0 := fun h0 ↦
                hm_ne (by rw [h0, Polynomial.coeff_zero])
              obtain ⟨t₀, ht₀_ne, ht₀_ev⟩ := exists_eval_ne_zero_notMem ({0} : Finset ℂ) hne_poly
              simp only [Finset.mem_singleton] at ht₀_ne
              apply ht₀_ev
              rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub]
              have hX_qcol : t₀ * (qcol b).eval t₀ =
                  ∑ j : Fin d, c' j * (A b (emb j)).eval t₀ := by
                have hx := congrFun hsum_col b
                have hev := congrArg (Polynomial.eval t₀) hx.symm
                have hsum_eq : ∑ a : ι, cfull a • A b a =
                    ∑ j : Fin d, Polynomial.C (c' j) * A b (emb j) := by
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
                  · rw [Finset.sum_map]
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    have hex' : ∃ k : Fin d, emb k = emb j := ⟨j, rfl⟩
                    have hch' : hex'.choose = j := emb.injective hex'.choose_spec
                    dsimp only [cfull]
                    simp only [hex', ↓reduceDIte, hch', smul_eq_mul]
                  · intro a _ ha_not
                    have hnot : ¬ ∃ k : Fin d, emb k = a := by
                      rintro ⟨k, rfl⟩
                      exact ha_not (Finset.mem_map_of_mem emb (Finset.mem_univ k))
                    dsimp only [cfull]
                    simp only [hnot, ↓reduceDIte, zero_smul]
                rw [hsum_eq] at hev
                simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X,
                  poly_eval_sum, Polynomial.eval_C] at hev
                exact hev
              let lb : V →ₗ[ℂ] ℂ := (Finsupp.lapply b).comp e.repr.toLinearMap
              have hq_lb : (exists_poly_linearForm lb hq_poly).choose.eval t₀ = lb (q t₀) :=
                (exists_poly_linearForm lb hq_poly).choose_spec t₀
              have hX_q : t₀ * lb (q t₀) = ∑ j : Fin d, c' j * (A b (emb j)).eval t₀ := by
                have h1 : t₀ * lb (q t₀) = lb (t₀ • q t₀) := (map_smul lb t₀ (q t₀)).symm
                rw [h1, hq_eq t₀, map_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [map_smul, smul_eq_mul, hA t₀ b (emb j)]
                have hex' : ∃ k : Fin d, emb k = emb j := ⟨j, rfl⟩
                have hch' : hex'.choose = j := emb.injective hex'.choose_spec
                simp only [hex', ↓reduceDIte, hch']
                rfl
              rw [mul_sub, hX_qcol, hq_lb, hX_q, sub_self]
            have hp_diff0 : p_diff = 0 :=
              (mul_eq_zero.mp hp_mul0).resolve_left Polynomial.X_ne_zero
            have hqcol_eq : qcol b =
                (exists_poly_linearForm
                  ((Finsupp.lapply b).comp e.repr.toLinearMap) hq_poly).choose :=
              sub_eq_zero.mp hp_diff0
            rw [hqcol_eq]
            exact (exists_poly_linearForm
              ((Finsupp.lapply b).comp e.repr.toLinearMap) hq_poly).choose_spec t
          · have hcol_eq : Anext b a = A b a := by simp [Anext, ha]
            rw [hcol_eq, hA t b a]
            split_ifs with h
            · have hne : h.choose ≠ j₀ := fun hk ↦ ha (hk ▸ h.choose_spec).symm
              simp [Pnext, hne]
            · rfl
        have hdet_rel : Polynomial.X * Anext.det = A.det := by
          rw [← Matrix.det_updateCol_smul, ← hsum_col, Matrix.det_updateCol_sum, hcfull_j₀,
            one_smul]
        have hAnext_ne : Anext.det ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hdet_rel
          exact hAdet hdet_rel.symm
        have hAnext_deg : Anext.det.natDegree ≤ N := by
          have h1 : A.det.natDegree = 1 + Anext.det.natDegree := by
            rw [← hdet_rel, Polynomial.natDegree_mul Polynomial.X_ne_zero hAnext_ne,
              Polynomial.natDegree_X]
          omega
        obtain ⟨Q, hQ_poly, hQ_li0, hQ_span⟩ :=
          ih Pnext Anext hPnext hAnext_eval hAnext_ne hAnext_deg
        refine ⟨Q, hQ_poly, hQ_li0, fun t ht ↦ ?_⟩
        rw [hQ_span t ht]
        exact span_range_eq_of_divX_step Pcur j₀ c' hc'j₀ q hq_eq ht
  exact hind A₀.det.natDegree P A₀ hP hA₀ hA₀_ne le_rfl

/-- **Openness of spanning along a polynomial frame**: if the translates of `span (range (Q · 0))`
under `g : Fin m → G` span `V`, then there exists `t ≠ 0` such that the translates of
`span (range (Q · t))` under `g` also span `V`. -/
theorem exists_ne_zero_iSup_groupTranslate_eq_top {G : Type*} [Group G]
    (ρ : Representation ℂ G V) {d m : ℕ} {Q : Fin d → ℂ → V}
    (hQ : ∀ j : Fin d, IsPolyVecCurve (Q j)) (g : Fin m → G)
    (hspan : (⨆ a : Fin m,
      groupTranslate ρ (Submodule.span ℂ (Set.range fun j : Fin d ↦ Q j 0)) (g a)) = ⊤) :
    ∃ t : ℂ, t ≠ 0 ∧
      (⨆ a : Fin m,
        groupTranslate ρ (Submodule.span ℂ (Set.range fun j : Fin d ↦ Q j t)) (g a)) = ⊤ := by
  classical
  let t₀ : Set V := Set.range fun p : Fin m × Fin d ↦ ρ (g p.1) (Q p.2 0)
  have ht₀_span : (⊤ : Submodule ℂ V) ≤ Submodule.span ℂ t₀ := by
    rw [← hspan]
    refine iSup_le fun a ↦ ?_
    rw [groupTranslate_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨(a, j), rfl⟩
  have he_emp : LinearIndepOn ℂ id (∅ : Set V) := linearIndepOn_empty ℂ id
  have hsub_emp : (∅ : Set V) ⊆ t₀ := Set.empty_subset t₀
  let ι : Type _ := he_emp.extend hsub_emp
  let e : Module.Basis ι ℂ V := Module.Basis.extendLe he_emp hsub_emp ht₀_span
  have hι_fin : Finite ι := (FiniteDimensional.fintypeBasisIndex e).finite
  obtain ⟨_⟩ := nonempty_fintype ι
  have hmem_t₀ : ∀ u : ι, ∃ p : Fin m × Fin d, ρ (g p.1) (Q p.2 0) = e u := by
    intro u
    have hu : (u : V) ∈ t₀ := he_emp.extend_subset hsub_emp u.2
    have heu : e u = (u : V) := Module.Basis.extendLe_apply_self he_emp hsub_emp ht₀_span u
    rw [heu]
    exact hu
  choose pair_of hpair_of using hmem_t₀
  let curve_u (u : ι) (t : ℂ) : V := ρ (g (pair_of u).1) (Q (pair_of u).2 t)
  have hcurve_poly : ∀ u : ι, IsPolyVecCurve (curve_u u) := fun u ↦
    isPolyVecCurve_map (ρ (g (pair_of u).1)) (hQ (pair_of u).2)
  have hentry : ∀ v u : ι, ∃ q : Polynomial ℂ, ∀ t : ℂ, q.eval t = e.repr (curve_u u t) v := by
    intro v u
    exact exists_poly_linearForm ((Finsupp.lapply v).comp e.repr.toLinearMap) (hcurve_poly u)
  choose q hq using hentry
  let A : Matrix ι ι (Polynomial ℂ) := fun v u ↦ q v u
  have hA0_det : A.det.eval 0 = 1 := by
    rw [eval_polyMat_det]
    have hone : (Matrix.of fun v u : ι ↦ (A v u).eval 0) = 1 := by
      ext v u
      rw [Matrix.of_apply, hq v u 0]
      change e.repr (ρ (g (pair_of u).1) (Q (pair_of u).2 0)) v = _
      rw [hpair_of u, Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
      by_cases hvu : v = u
      · subst hvu
        simp
      · simp [hvu, Ne.symm hvu]
    rw [hone, Matrix.det_one]
  have hAdet_ne : A.det ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hA0_det
    exact zero_ne_one hA0_det
  obtain ⟨t, ht0, ht_det⟩ := exists_eval_ne_zero_notMem ({0} : Finset ℂ) hAdet_ne
  simp only [Finset.mem_singleton] at ht0
  rw [eval_polyMat_det] at ht_det
  have hM_eq : (Matrix.of fun v u : ι ↦ (A v u).eval t) =
      Matrix.of fun v u : ι ↦ e.repr (curve_u u t) v := by
    ext v u
    exact hq v u t
  rw [hM_eq] at ht_det
  have hli_t : LinearIndependent ℂ (fun u : ι ↦ curve_u u t) :=
    linearIndependent_of_det_ne_zero e ht_det
  have hspan_t : Submodule.span ℂ (Set.range fun u : ι ↦ curve_u u t) = ⊤ := by
    rcases isEmpty_or_nonempty ι with h_emp | h_ne
    · have htop_eq : (⊤ : Submodule ℂ V) = Submodule.span ℂ (Set.range e) := e.span_eq.symm
      have hrng_e : Set.range e = (∅ : Set V) := by
        ext z
        simp
      have hrng_c : Set.range (fun u : ι ↦ curve_u u t) = (∅ : Set V) := by
        ext z
        simp
      rw [hrng_c]
      rw [hrng_e] at htop_eq
      exact htop_eq.symm
    · exact hli_t.span_eq_top_of_card_eq_finrank (Module.finrank_eq_card_basis e).symm
  refine ⟨t, ht0, top_le_iff.mp ?_⟩
  rw [← hspan_t, Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  let a : Fin m := (pair_of u).1
  let j : Fin d := (pair_of u).2
  have hmem_a :
      curve_u u t ∈
        groupTranslate ρ (Submodule.span ℂ (Set.range fun i : Fin d ↦ Q i t)) (g a) :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)
  exact Submodule.mem_iSup_of_mem a hmem_a

end PolyFrameDeterminants

end Papers.arxiv_2609_06023
