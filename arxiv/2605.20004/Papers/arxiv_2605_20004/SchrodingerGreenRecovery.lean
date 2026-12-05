module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20004.GreenInteriorSymbols

/-!
# Triangular Structure of Schrödinger Green Interior Symbols

Universal differential-polynomial triangular expansion of the even-order homogeneous interior
symbol components $\sigma_{-2k-2}(G_q)(x, \xi)$ ($k \ge 1$) of the Dirichlet Schrödinger Green's
operator $G_q = (-\Delta_D + q)^{-1}$ in Lean with standard Lean axioms for Cătălin I. Cârstea,
*"A note on several inverse problems with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `schrodLowerMonomialCount`, `schrodLowerMonomialDeg`, `schrodLowerMonomialWord`,
  `schrodLowerMonomialCoeff`: universal combinatorial and frequency-coefficient data of the
  lower-order differential polynomial $P_k$ in $\sigma_{-2k-2}(G_q)(x, \xi)$.
* `schrodLowerMonomialDeg_le`, `schrodLowerMonomialDeg_pos`, `schrodLowerMonomialDeg_two`:
  degree bounds $1 \le \deg \le k - 1$ on every lower-order monomial (and $\deg = 1$ for $k = 2$).
* `schrodLowerMonomialWord_length_le`: derivative-order bound $|\alpha| \le 2k - 2$ on every
  factor $\partial^\alpha q(x)$ appearing in $P_k$.
* `schrodLowerMonomialCoeff_smul`: positive homogeneity of degree $-2k - 2$ in $\xi$ for each
  universal frequency coefficient of $P_k$.
* `interiorSymbolCoeff_schrodingerGreen_even_eq`: triangular decomposition of
  $\sigma_{-2k-2}(G_q)(x, \xi)$.

## Source correspondence

* `\label{lem:Green-symbol-triangular}`, `\label{eq:triangular-Green-symbol}`:
  `schrodLowerMonomialCount`, `schrodLowerMonomialDeg`, `schrodLowerMonomialWord`,
  `schrodLowerMonomialCoeff`, `schrodLowerMonomialDeg_le`, `schrodLowerMonomialDeg_pos`,
  `schrodLowerMonomialWord_length_le`, `schrodLowerMonomialCoeff_smul`,
  `interiorSymbolCoeff_schrodingerGreen_even_eq`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set
open TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal NNReal Real RealInnerProductSpace

local notation:max "eVec " j:max => EuclideanSpace.single j (1 : ℝ)

/-! ### 1. Triangular Structure of Schrödinger Green Symbols (`lem:Green-symbol-triangular`) -/

section TriangularGreenSymbol

private structure PotMonomial (n : ℕ) where
  coeff : ℂ
  words : List (List (Fin n))

private def PotMonomial.eval {n : ℕ} (m : PotMonomial n) (q_ext : CoordinateSpace n → ℝ)
    (x : CoordinateSpace n) : ℂ :=
  m.coeff * (m.words.map fun w ↦ (TauCeti.coordinateDeriv (A := ℝ) w q_ext x : ℂ)).prod

private def evalPotPoly {n : ℕ} (L : List (PotMonomial n)) (q_ext : CoordinateSpace n → ℝ)
    (x : CoordinateSpace n) : ℂ :=
  (L.map fun m ↦ m.eval q_ext x).sum

private lemma evalPotPoly_append {n : ℕ} (L₁ L₂ : List (PotMonomial n))
    (q_ext : CoordinateSpace n → ℝ) (x : CoordinateSpace n) :
    evalPotPoly (L₁ ++ L₂) q_ext x = evalPotPoly L₁ q_ext x + evalPotPoly L₂ q_ext x := by
  simp [evalPotPoly]

private def scalePotPoly {n : ℕ} (c : ℂ) (L : List (PotMonomial n)) : List (PotMonomial n) :=
  L.map fun m ↦ ⟨c * m.coeff, m.words⟩

private lemma evalPotPoly_scale {n : ℕ} (c : ℂ) (L : List (PotMonomial n))
    (q_ext : CoordinateSpace n → ℝ) (x : CoordinateSpace n) :
    evalPotPoly (scalePotPoly c L) q_ext x = c * evalPotPoly L q_ext x := by
  induction L with
  | nil => simp [evalPotPoly, scalePotPoly]
  | cons m L ih =>
    simp only [scalePotPoly, List.map_cons, evalPotPoly, List.sum_cons] at ih ⊢
    rw [ih]; dsimp [PotMonomial.eval]; ring

private def derivPotWords {n : ℕ} (j : Fin n) :
    List (List (Fin n)) → List (List (List (Fin n)))
  | [] => []
  | w :: ws => ((j :: w) :: ws) :: (derivPotWords j ws).map (w :: ·)

private lemma derivPotWords_length {n : ℕ} (j : Fin n) (ws : List (List (Fin n))) :
    ∀ ws' ∈ derivPotWords j ws, ws'.length = ws.length := by
  induction ws with
  | nil => simp [derivPotWords]
  | cons w ws ih =>
    intro ws' hmem
    simp only [derivPotWords, List.mem_cons, List.mem_map] at hmem
    rcases hmem with rfl | ⟨u, hu, rfl⟩
    · simp
    · simp [ih u hu]

private lemma derivPotWords_word_length {n : ℕ} (j : Fin n) (ws : List (List (Fin n)))
    {B : ℕ} (hB : ∀ w ∈ ws, w.length ≤ B) :
    ∀ ws' ∈ derivPotWords j ws, ∀ u ∈ ws', u.length ≤ B + 1 := by
  induction ws with
  | nil => simp [derivPotWords]
  | cons w ws ih =>
    intro ws' hmem u hu
    simp only [derivPotWords, List.mem_cons, List.mem_map] at hmem
    rcases hmem with rfl | ⟨v, hv, rfl⟩
    · simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · simpa using Nat.succ_le_succ (hB w List.mem_cons_self)
      · exact (hB u (List.mem_cons_of_mem w hu)).trans (Nat.le_succ B)
    · simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact (hB u List.mem_cons_self).trans (Nat.le_succ B)
      · exact ih (fun z hz ↦ hB z (List.mem_cons_of_mem w hz)) v hv u hu

private def derivPotPoly {n : ℕ} (j : Fin n) (L : List (PotMonomial n)) : List (PotMonomial n) :=
  L.flatMap fun m ↦ (derivPotWords j m.words).map fun ws' ↦ ⟨m.coeff, ws'⟩

private lemma contDiff_words_prod {n : ℕ} (ws : List (List (Fin n)))
    {q_ext : CoordinateSpace n → ℝ} (hq : ContDiff ℝ ∞ q_ext) :
    ContDiff ℝ ∞
      fun y ↦ (ws.map fun u ↦ (TauCeti.coordinateDeriv (A := ℝ) u q_ext y : ℂ)).prod := by
  induction ws with
  | nil => simpa using contDiff_const
  | cons u us ih =>
    simpa [List.map_cons, List.prod_cons] using
      (Complex.ofRealCLM.contDiff.comp (hq.coordinateDeriv u)).mul ih

private lemma contDiff_evalPotPoly {n : ℕ} (L : List (PotMonomial n))
    {q_ext : CoordinateSpace n → ℝ} (hq : ContDiff ℝ ∞ q_ext) :
    ContDiff ℝ ∞ fun y ↦ evalPotPoly L q_ext y := by
  induction L with
  | nil => simpa [evalPotPoly] using contDiff_const
  | cons m L ih =>
    simp only [evalPotPoly, List.map_cons, List.sum_cons]
    exact (contDiff_const.mul (contDiff_words_prod m.words hq)).add ih

private lemma derivPotWords_eval {n : ℕ} (j : Fin n) (ws : List (List (Fin n)))
    {q_ext : CoordinateSpace n → ℝ} (hq : ContDiff ℝ ∞ q_ext) (x : CoordinateSpace n) :
    ((derivPotWords j ws).map fun ws' ↦
        (ws'.map fun w ↦ (TauCeti.coordinateDeriv (A := ℝ) w q_ext x : ℂ)).prod).sum =
      TauCeti.coordinateDeriv [j]
        (fun y ↦ (ws.map fun w ↦ (TauCeti.coordinateDeriv (A := ℝ) w q_ext y : ℂ)).prod) x := by
  induction ws generalizing x with
  | nil =>
    have h0 : TauCeti.coordinateDeriv [j] (fun _ : CoordinateSpace n ↦ (1 : ℂ)) x = 0 := by
      simpa using congrFun (TauCeti.coordinateDeriv_const (1 : ℂ) (by simp : ([j] : List (Fin n)) ≠
        [])) x
    simpa [derivPotWords] using h0.symm
  | cons w ws ih =>
    have hd1 : DifferentiableAt ℝ (fun y ↦ (TauCeti.coordinateDeriv (A := ℝ) w q_ext y : ℂ)) x :=
      (Complex.ofRealCLM.contDiff.comp (hq.coordinateDeriv w)).differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ
        (fun y ↦ (ws.map fun u ↦ (TauCeti.coordinateDeriv (A := ℝ) u q_ext y : ℂ)).prod) x :=
      (contDiff_words_prod ws hq).differentiable (by simp) x
    have hprod_fn :
        (fun y ↦ ((w :: ws).map fun u ↦ (TauCeti.coordinateDeriv (A := ℝ) u q_ext y : ℂ)).prod) =
          (fun y ↦ (TauCeti.coordinateDeriv (A := ℝ) w q_ext y : ℂ)) *
            (fun y ↦ (ws.map fun u ↦ (TauCeti.coordinateDeriv (A := ℝ) u q_ext y : ℂ)).prod) := by
      ext y; simp [List.map_cons, List.prod_cons]
    rw [hprod_fn, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv]
    simp only [derivPotWords, List.map_cons, List.map_map, Function.comp_def, List.sum_cons,
      List.prod_cons, add_apply, smul_apply, smul_eq_mul]
    have hsum_mul : ((derivPotWords j ws).map fun l ↦
        (TauCeti.coordinateDeriv (A := ℝ) w q_ext x : ℂ) *
          (l.map fun u ↦ (TauCeti.coordinateDeriv (A := ℝ) u q_ext x : ℂ)).prod).sum =
        (TauCeti.coordinateDeriv (A := ℝ) w q_ext x : ℂ) *
          ((derivPotWords j ws).map fun l ↦
            (l.map fun u ↦ (TauCeti.coordinateDeriv (A := ℝ) u q_ext x : ℂ)).prod).sum := by
      induction derivPotWords j ws with
      | nil => simp
      | cons a l ihl => simp [List.map_cons, List.sum_cons, ihl, mul_add]
    rw [hsum_mul, ih x, TauCeti.coordinateDeriv_cons]
    have hofReal : fderiv ℝ (fun y ↦ (TauCeti.coordinateDeriv (A := ℝ) w q_ext y : ℂ)) x (eVec j) =
        (fderiv ℝ (TauCeti.coordinateDeriv (A := ℝ) w q_ext) x (eVec j) : ℂ) := by
      have hh := Complex.ofRealCLM.hasFDerivAt.comp x
        ((hq.coordinateDeriv w).differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ (Complex.ofRealCLM ∘ TauCeti.coordinateDeriv (A := ℝ) w q_ext) x (eVec j) = _
      rw [hh.fderiv]; simp
    rw [hofReal, TauCeti.coordinateDeriv_cons]
    simp only [TauCeti.coordinateDeriv_nil]
    ring

private lemma evalPotPoly_deriv {n : ℕ} (j : Fin n) (L : List (PotMonomial n))
    {q_ext : CoordinateSpace n → ℝ} (hq : ContDiff ℝ ∞ q_ext) (x : CoordinateSpace n) :
    evalPotPoly (derivPotPoly j L) q_ext x =
      TauCeti.coordinateDeriv [j] (fun y ↦ evalPotPoly L q_ext y) x := by
  induction L generalizing x with
  | nil =>
    have h0 : TauCeti.coordinateDeriv [j] (fun _ : CoordinateSpace n ↦ (0 : ℂ)) x = 0 := by
      simpa using congrFun
        (TauCeti.coordinateDeriv_const (0 : ℂ) (by simp : ([j] : List (Fin n)) ≠ [])) x
    simpa [derivPotPoly, evalPotPoly] using h0.symm
  | cons m L ih =>
    have hcdm : ContDiff ℝ ∞ fun y ↦ m.eval q_ext y :=
      contDiff_const.mul (contDiff_words_prod m.words hq)
    have hcdL := contDiff_evalPotPoly L hq
    have hadd : (fun y ↦ evalPotPoly (m :: L) q_ext y) =
        (fun y ↦ m.eval q_ext y) + (fun y ↦ evalPotPoly L q_ext y) := by
      ext y; simp [evalPotPoly, List.map_cons, List.sum_cons]
    rw [hadd, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      fderiv_add (hcdm.differentiable (by simp) x) (hcdL.differentiable (by simp) x), add_apply]
    have hcons : derivPotPoly j (m :: L) =
        ((derivPotWords j m.words).map fun ws' ↦ ⟨m.coeff, ws'⟩) ++ derivPotPoly j L := rfl
    rw [hcons, evalPotPoly_append, ih x, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    congr 1
    have hsmul : evalPotPoly ((derivPotWords j m.words).map fun ws' ↦ ⟨m.coeff, ws'⟩) q_ext x =
        m.coeff * ((derivPotWords j m.words).map fun ws' ↦
          (ws'.map fun w ↦ (TauCeti.coordinateDeriv (A := ℝ) w q_ext x : ℂ)).prod).sum := by
      induction derivPotWords j m.words with
      | nil => simp [evalPotPoly]
      | cons ws' l ihl =>
        simp only [List.map_cons, evalPotPoly, List.sum_cons] at ihl ⊢
        rw [ihl]; dsimp [PotMonomial.eval]; ring
    rw [hsmul, derivPotWords_eval j m.words hq x]
    have hmul : HasFDerivAt
        (fun y ↦ m.coeff *
          (m.words.map fun w ↦ (TauCeti.coordinateDeriv (A := ℝ) w q_ext y : ℂ)).prod)
        (m.coeff • fderiv ℝ
          (fun y ↦ (m.words.map fun w ↦ (TauCeti.coordinateDeriv (A := ℝ) w q_ext y : ℂ)).prod)
          x) x :=
      ((contDiff_words_prod m.words hq).differentiable (by simp) x).hasFDerivAt.const_smul m.coeff
    change _ = fderiv ℝ (fun y ↦ m.coeff *
      (m.words.map fun w ↦ (TauCeti.coordinateDeriv (A := ℝ) w q_ext y : ℂ)).prod) x (eVec j)
    rw [hmul.fderiv]; simp [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

private def iterDerivPotPoly {n : ℕ} : List (Fin n) → List (PotMonomial n) → List (PotMonomial n)
  | [], L => L
  | j :: α, L => derivPotPoly j (iterDerivPotPoly α L)

private lemma evalPotPoly_iterDerivPotPoly {n : ℕ} (α : List (Fin n)) (L : List (PotMonomial n))
    {q_ext : CoordinateSpace n → ℝ} (hq : ContDiff ℝ ∞ q_ext) (x : CoordinateSpace n) :
    evalPotPoly (iterDerivPotPoly α L) q_ext x =
      TauCeti.coordinateDeriv α (fun y ↦ evalPotPoly L q_ext y) x := by
  induction α generalizing x with
  | nil => simp [iterDerivPotPoly]
  | cons j α ih =>
    rw [iterDerivPotPoly, evalPotPoly_deriv j _ hq x, TauCeti.coordinateDeriv_cons]
    have hfun : (fun y ↦ evalPotPoly (iterDerivPotPoly α L) q_ext y) =
        TauCeti.coordinateDeriv α (fun y ↦ evalPotPoly L q_ext y) := funext fun y ↦ ih y
    rw [hfun, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

private lemma iterDerivPotPoly_bounds {n : ℕ} (α : List (Fin n)) (L : List (PotMonomial n))
    {D B : ℕ} (hD : ∀ m ∈ L, m.words.length ≤ D) (hB : ∀ m ∈ L, ∀ w ∈ m.words, w.length ≤ B) :
    (∀ m ∈ iterDerivPotPoly α L, m.words.length ≤ D) ∧
      (∀ m ∈ iterDerivPotPoly α L, ∀ w ∈ m.words, w.length ≤ B + α.length) := by
  induction α with
  | nil => exact ⟨hD, fun m hm w hw ↦ by simpa using hB m hm w hw⟩
  | cons j α ih =>
    refine ⟨fun m hm ↦ ?_, fun m hm w hw ↦ ?_⟩
    · simp only [iterDerivPotPoly, derivPotPoly, List.mem_flatMap, List.mem_map] at hm
      rcases hm with ⟨m₀, hm₀, ws', hws', rfl⟩
      rw [derivPotWords_length j m₀.words ws' hws']
      exact ih.1 m₀ hm₀
    · simp only [iterDerivPotPoly, derivPotPoly, List.mem_flatMap, List.mem_map] at hm
      rcases hm with ⟨m₀, hm₀, ws', hws', rfl⟩
      simpa [List.length_cons, Nat.add_assoc] using
        derivPotWords_word_length j m₀.words (ih.2 m₀ hm₀) ws' hws' w hw

private def allWords (n : ℕ) : (m : ℕ) → List (List (Fin n))
  | 0 => [[]]
  | m + 1 => (List.finRange n).flatMap fun j ↦ (allWords n m).map (j :: ·)

private lemma allWords_length {n m : ℕ} {w : List (Fin n)} (hw : w ∈ allWords n m) :
    w.length = m := by
  induction m generalizing w with
  | zero =>
    rw [allWords, List.mem_singleton] at hw
    subst hw; rfl
  | succ m ih =>
    simp only [allWords, List.mem_flatMap, List.mem_map] at hw
    rcases hw with ⟨j, _, u, hu, rfl⟩
    simp [ih hu]

private lemma sum_fin_eq_list_sum_allWords {n m : ℕ} {M : Type*} [AddCommMonoid M]
    (g : List (Fin n) → M) :
    (∑ w : Fin m → Fin n, g (List.ofFn w)) = ((allWords n m).map g).sum := by
  induction m generalizing g with
  | zero => rw [Fintype.sum_unique]; simp [allWords, List.ofFn_zero]
  | succ m ih =>
    let e : (Fin (m + 1) → Fin n) ≃ Fin n × (Fin m → Fin n) :=
      ⟨fun w ↦ (w 0, fun i ↦ w i.succ), fun p ↦ Fin.cons p.1 p.2,
        fun w ↦ by ext i; cases i using Fin.cases with | zero => rfl | succ i => rfl,
        fun ⟨_, _⟩ ↦ rfl⟩
    rw [Fintype.sum_equiv e _ (fun p ↦ g (p.1 :: List.ofFn p.2)) fun w ↦ by
      simp [e, List.ofFn_succ], Fintype.sum_prod_type]
    simp_rw [fun j : Fin n ↦ ih (fun l ↦ g (j :: l))]
    have hflat : ∀ (l : List (Fin n)) (f : Fin n → List (List (Fin n))) (h : List (Fin n) → M),
        ((l.flatMap f).map h).sum = (l.map fun a ↦ ((f a).map h).sum).sum := by
      intro l f h; induction l with
      | nil => simp
      | cons a l ihl => simp [List.flatMap_cons, List.sum_append, ihl]
    rw [allWords, hflat, ← (Fin.sum_univ_def _).symm]
    congr 1; simp [List.map_map, Function.comp_def]

private def schrodSymbolPolyAux (n : ℕ) : (m : ℕ) → (j : ℕ) → j ≤ m →
    CoordinateSpace n → List (PotMonomial n)
  | 0, _, _, ξ => [⟨((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ), []⟩]
  | _ + 1, 0, _, ξ => [⟨((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ), []⟩]
  | s + 1, k + 1, hk, ξ =>
    let term0 := (List.range (k + 1)).flatMap fun j ↦
      if hj : j ≤ s then
        let m' := k + 1 - j
        let c₀ : ℂ := -((-Complex.I) ^ m' / (m'.factorial : ℂ)) * ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)
        (allWords n m').flatMap fun w ↦
          scalePotPoly
            (c₀ * (TauCeti.coordinateDeriv (A := ℝ) w (fun η ↦ ‖η‖ ^ (2 : ℝ)) ξ : ℂ))
            (iterDerivPotPoly w (schrodSymbolPolyAux n s j hj ξ))
      else []
    let term2 :=
      if hk1 : 1 ≤ k then
        scalePotPoly (-((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ))
          ((schrodSymbolPolyAux n s (k - 1) (by omega) ξ).map fun pm ↦ ⟨pm.coeff, [] :: pm.words⟩)
      else []
    term0 ++ term2

private lemma schrodSymbolPolyAux_zero (n : ℕ) (ξ : CoordinateSpace n) :
    schrodSymbolPolyAux n 0 0 le_rfl ξ = [⟨((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ), []⟩] := rfl

private lemma flatMap_congr_left {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self,
      ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

private lemma schrodSymbolPolyAux_irrel (n : ℕ) :
    ∀ (m₁ m₂ j : ℕ) (h₁ : j ≤ m₁) (h₂ : j ≤ m₂) (ξ : CoordinateSpace n),
      schrodSymbolPolyAux n m₁ j h₁ ξ = schrodSymbolPolyAux n m₂ j h₂ ξ := by
  intro m₁
  induction m₁ with
  | zero =>
    intro m₂ j h₁ h₂ ξ
    have hj : j = 0 := by omega
    subst hj
    cases m₂ with
    | zero => rfl
    | succ s₂ => rfl
  | succ s₁ ih =>
    intro m₂ j h₁ h₂ ξ
    cases j with
    | zero => cases m₂ with | zero => rfl | succ _ => rfl
    | succ k =>
      cases m₂ with
      | zero => omega
      | succ s₂ =>
        dsimp only [schrodSymbolPolyAux]
        congr 1
        · refine flatMap_congr_left fun j hj ↦ ?_
          have hj_lt : j < k + 1 := List.mem_range.mp hj
          split_ifs with hA hB hB
          · refine flatMap_congr_left fun w _ ↦ ?_
            rw [ih s₂ j hA hB ξ]
          · omega
          · omega
          · rfl
        · split_ifs
          · congr 2
            exact ih s₂ (k - 1) _ _ ξ
          · rfl

private def schrodSymbolPoly (n m : ℕ) (ξ : CoordinateSpace n) : List (PotMonomial n) :=
  schrodSymbolPolyAux n m m le_rfl ξ

private lemma schrodSymbolPoly_zero (n : ℕ) (ξ : CoordinateSpace n) :
    schrodSymbolPoly n 0 ξ = [⟨((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ), []⟩] := rfl

private lemma schrodSymbolPoly_succ (n s : ℕ) (ξ : CoordinateSpace n) :
    schrodSymbolPoly n (s + 1) ξ =
      ((List.range (s + 1)).flatMap fun j ↦
        let m' := s + 1 - j
        let c₀ : ℂ := -((-Complex.I) ^ m' / (m'.factorial : ℂ)) * ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)
        (allWords n m').flatMap fun w ↦
          scalePotPoly (c₀ * (TauCeti.coordinateDeriv (A := ℝ) w (fun η ↦ ‖η‖ ^ (2 : ℝ)) ξ : ℂ))
            (iterDerivPotPoly w (schrodSymbolPoly n j ξ))) ++
      (if 1 ≤ s then
        scalePotPoly (-((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ))
          ((schrodSymbolPoly n (s - 1) ξ).map fun pm ↦ ⟨pm.coeff, [] :: pm.words⟩)
      else []) := by
  dsimp only [schrodSymbolPoly, schrodSymbolPolyAux]
  congr 1
  · refine flatMap_congr_left fun j hj ↦ ?_
    have hj_le : j ≤ s := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
    rw [dite_eq_left_of_eq_true (eq_true hj_le)]
    refine flatMap_congr_left fun w _ ↦ ?_
    rw [schrodSymbolPolyAux_irrel n s j j hj_le le_rfl ξ]
  · split_ifs
    · congr 2
      exact schrodSymbolPolyAux_irrel n s (s - 1) (s - 1) _ le_rfl ξ
    · rfl

private lemma schrod_rightInverseTerms_eq_evalPotPoly {n : ℕ}
    {q_ext : CoordinateSpace n → ℝ} (hq : ContDiff ℝ ∞ q_ext)
    (hp : (divSchrodClassical (fun _ ↦ 1) q_ext contDiff_const hq).principal.IsElliptic) :
    ∀ (m : ℕ) (x : CoordinateSpace n) {ξ : CoordinateSpace n}, ξ ≠ 0 →
      ((divSchrodClassical (fun _ ↦ 1) q_ext contDiff_const hq).rightInverseTerms hp m).coefficient
        (x, ξ) =
      (evalPotPoly (schrodSymbolPoly n m ξ) q_ext x) • ContinuousLinearMap.id ℂ ℂ := by
  let P := divSchrodClassical (fun _ ↦ 1) q_ext contDiff_const hq
  have hterm1 : P.term 1 = 0 := by
    refine HomogeneousSymbol.ext (funext fun ⟨x, ξ⟩ ↦ ContinuousLinearMap.ext_ring ?_)
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · simp only [P, term_divSchrodClassical_one, HomogeneousSymbol.coefficient_castDegree,
        coefficient_divSchrodOrder1_of_ne_zero _ _ _ hξ, HomogeneousSymbol.coefficient_zero,
        Pi.zero_apply, zero_apply]
      have hld : ∀ j : Fin n, lineDeriv ℝ (fun _ : CoordinateSpace n ↦ (1 : ℝ)) x (eVec j) = 0 :=
        fun j ↦ by simp [(differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv]
      simp [hld]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x ξ hξ
    cases m with
    | zero =>
      apply ContinuousLinearMap.ext_ring
      rw [schrodSymbolPoly_zero, evalPotPoly, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, PotMonomial.eval, List.map_nil, List.prod_nil, mul_one,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      exact schrod_rightInverseTerms_zero hq hp x hξ
    | succ s =>
      rw [ClassicalSymbol.coefficient_rightInverseTerms_succ,
        principal_divSchrodClassical, coefficient_divSchrodPrincipal_of_ne_zero _ _ x hξ,
        ContinuousLinearMap.inverse_smul, ContinuousLinearMap.inverse_id]
      have h_inv : ((1 * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ = ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
        rw [one_mul, ← Complex.ofReal_inv, ← Real.rpow_natCast ‖ξ‖ 2,
          ← Real.rpow_neg (norm_nonneg ξ), Nat.cast_ofNat]
      rw [h_inv, schrodSymbolPoly_succ, evalPotPoly_append]
      rw [add_smul (R := ℂ) (M := ℂ →L[ℂ] ℂ)]
      have hsplit_i : ∀ j ∈ Finset.range (s + 1),
          (∑ i ∈ Finset.range (s + 2),
            if i + j ≤ s + 1 then
              (HomogeneousSymbol.sharpTerm (s + 1 - (i + j)) (P.term i)
                (P.rightInverseTerms hp j)).coefficient (x, ξ)
            else 0) =
          (HomogeneousSymbol.sharpTerm (s + 1 - j) (P.term 0)
              (P.rightInverseTerms hp j)).coefficient (x, ξ) +
            (if 2 + j ≤ s + 1 then
              (HomogeneousSymbol.sharpTerm (s + 1 - (2 + j)) (P.term 2)
                (P.rightInverseTerms hp j)).coefficient (x, ξ)
            else 0) := by
        intro j hj
        have hj_le : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.1 hj)
        have hstep :
            (∑ i ∈ Finset.range (s + 2),
              if i + j ≤ s + 1 then
                (HomogeneousSymbol.sharpTerm (s + 1 - (i + j)) (P.term i)
                  (P.rightInverseTerms hp j)).coefficient (x, ξ)
              else 0) =
            ∑ i ∈ Finset.range (s + 3),
              if i + j ≤ s + 1 then
                (HomogeneousSymbol.sharpTerm (s + 1 - (i + j)) (P.term i)
                  (P.rightInverseTerms hp j)).coefficient (x, ξ)
              else 0 := by
          rw [Finset.sum_range_succ (n := s + 2), ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
        have hrange : Finset.range (s + 3) =
            insert 0 (insert 1 (insert 2 ((Finset.range (s + 3)).filter fun i ↦ 3 ≤ i))) := by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
        rw [hstep, hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp)]
        have h0 : 0 + j ≤ s + 1 := by omega
        have h1 : (if 1 + j ≤ s + 1 then
            (HomogeneousSymbol.sharpTerm (s + 1 - (1 + j)) (P.term 1)
              (P.rightInverseTerms hp j)).coefficient (x, ξ) else 0) = 0 := by
          split_ifs with h1j
          · rw [hterm1, HomogeneousSymbol.coefficient_sharpTerm _ _ _ hξ]
            refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
            have hz : (fun η ↦ (0 : HomogeneousSymbol (CoordinateSpace n)
                (CoordinateSpace n) ℂ ℂ (2 - (1 : ℕ))).coefficient (x, η)) = 0 := by
              ext η; simp
            rw [hz, TauCeti.coordinateDeriv_zero, Pi.zero_apply, ContinuousLinearMap.zero_comp]
          · rfl
        have hge : ∑ i ∈ (Finset.range (s + 3)).filter (fun i ↦ 3 ≤ i),
            (if i + j ≤ s + 1 then
              (HomogeneousSymbol.sharpTerm (s + 1 - (i + j)) (P.term i)
                (P.rightInverseTerms hp j)).coefficient (x, ξ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi3 : 3 ≤ i := (Finset.mem_filter.1 hi).2
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi3
          split_ifs with hrj
          · rw [show P.term (r + 3) = 0 from term_divSchrodClassical_add_three _ _ _ _ r,
              HomogeneousSymbol.coefficient_sharpTerm _ _ _ hξ]
            refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
            have hz : (fun η ↦ (0 : HomogeneousSymbol (CoordinateSpace n)
                (CoordinateSpace n) ℂ ℂ (2 - ((r + 3 : ℕ) : ℝ))).coefficient (x, η)) = 0 := by
              ext η; simp
            rw [hz, TauCeti.coordinateDeriv_zero, Pi.zero_apply, ContinuousLinearMap.zero_comp]
          · rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0)), Nat.zero_add, h1, hge, zero_add,
          add_zero]
      rw [Finset.sum_congr rfl hsplit_i, Finset.sum_add_distrib, ContinuousLinearMap.comp_add,
        neg_add]
      congr 1
      · have hrange_eq : ∀ (m : ℕ) (f : ℕ → ℂ →L[ℂ] ℂ),
            (∑ j ∈ Finset.range m, f j) = ((List.range m).map f).sum := by
          intro m f; induction m with
          | zero => simp
          | succ m ihm => simp [Finset.sum_range_succ, List.range_succ, ihm]
        have hflat_eq : ∀ {α β : Type} (l : List α) (g : α → List β)
            (f : β → ℂ), ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
          intro _ _ l g f; induction l with
          | nil => simp
          | cons a l ihl => simp [List.flatMap_cons, List.sum_append, ihl]
        have hsmul_sum : ∀ {α : Type} (l : List α) (f : α → ℂ),
            ((l.map f).sum) • ContinuousLinearMap.id ℂ ℂ =
              (l.map fun a ↦ (f a) • ContinuousLinearMap.id ℂ ℂ).sum := by
          intro _ l f; induction l with
          | nil => simp only [List.map_nil, List.sum_nil, zero_smul]
          | cons a l ihl =>
            simp only [List.map_cons, List.sum_cons]
            rw [add_smul (R := ℂ) (M := ℂ →L[ℂ] ℂ), ihl]
        have hcomp_sum : ∀ {ι : Type} (L : ℂ →L[ℂ] ℂ) (t : Finset ι) (f : ι → ℂ →L[ℂ] ℂ),
            L.comp (∑ i ∈ t, f i) = ∑ i ∈ t, L.comp (f i) := by
          intro _ L t f; apply ContinuousLinearMap.ext_ring; simp [map_sum]
        rw [evalPotPoly, hflat_eq, hsmul_sum, ← hrange_eq, hcomp_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < s + 1 := Finset.mem_range.1 hj
        rw [HomogeneousSymbol.coefficient_sharpTerm _ _ (s + 1 - j) hξ,
          ContinuousLinearMap.comp_smul, ← neg_smul, hcomp_sum, Finset.smul_sum,
          sum_fin_eq_list_sum_allWords (fun w ↦
            -((-Complex.I) ^ (s + 1 - j) / ((s + 1 - j).factorial : ℂ)) •
              (((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ).comp
                ((TauCeti.coordinateDeriv w (fun η ↦ (P.term 0).coefficient (x, η)) ξ).comp
                  (TauCeti.coordinateDeriv w
                    (fun y ↦ (P.rightInverseTerms hp j).coefficient (y, ξ)) x))),
          hflat_eq, hsmul_sum]
        congr 1; refine List.map_congr_left fun w _ ↦ ?_
        change _ = evalPotPoly _ q_ext x • ContinuousLinearMap.id ℂ ℂ
        have hleft : TauCeti.coordinateDeriv w (fun η ↦ (P.term 0).coefficient (x, η)) ξ =
            (TauCeti.coordinateDeriv (A := ℝ) w (fun η ↦ ‖η‖ ^ (2 : ℝ)) ξ : ℂ) •
              ContinuousLinearMap.id ℂ ℂ := by
          have hev : (fun η ↦ (P.term 0).coefficient (x, η)) =ᶠ[𝓝 ξ]
              fun η ↦ ((‖η‖ ^ (2 : ℝ) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
            filter_upwards [isOpen_ne.mem_nhds hξ] with η hη
            simp [P, term_divSchrodClassical_zero,
              coefficient_divSchrodPrincipal_of_ne_zero _ _ x hη]
          rw [(hev.coordinateDeriv w).self_of_nhds]
          let L : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
            ContinuousLinearMap.smulRight Complex.ofRealCLM (ContinuousLinearMap.id ℂ ℂ)
          have hL : (fun η : CoordinateSpace n ↦
              ((‖η‖ ^ (2 : ℝ) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) =
              L ∘ fun η ↦ ‖η‖ ^ (2 : ℝ) := funext fun η ↦ by
            simp [L, ContinuousLinearMap.smulRight_apply]
          have hcd_norm : ContDiff ℝ ∞ (fun η : CoordinateSpace n ↦ ‖η‖ ^ (2 : ℝ)) := by
            simpa [Real.rpow_two] using
              (contDiff_id.norm_sq ℝ : ContDiff ℝ ∞ fun η : CoordinateSpace n ↦ ‖η‖ ^ 2)
          rw [hL, L.coordinateDeriv_comp_left w (hcd_norm.of_le (by simp)) ξ]
          simp [L, ContinuousLinearMap.smulRight_apply]
        have hright : TauCeti.coordinateDeriv w
            (fun y ↦ (P.rightInverseTerms hp j).coefficient (y, ξ)) x =
            (evalPotPoly (iterDerivPotPoly w (schrodSymbolPoly n j ξ)) q_ext x) •
              ContinuousLinearMap.id ℂ ℂ := by
          have heq : (fun y ↦ (P.rightInverseTerms hp j).coefficient (y, ξ)) =
              fun y ↦ (evalPotPoly (schrodSymbolPoly n j ξ) q_ext y) •
                ContinuousLinearMap.id ℂ ℂ :=
            funext fun y ↦ ih j hj_lt y hξ
          rw [heq]
          let L : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
              (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ
          have hL : (fun y ↦ (evalPotPoly (schrodSymbolPoly n j ξ) q_ext y) •
              ContinuousLinearMap.id ℂ ℂ) =
                L ∘ fun y ↦ evalPotPoly (schrodSymbolPoly n j ξ) q_ext y :=
            funext fun y ↦ by simp [L, ContinuousLinearMap.smulRight_apply]
          rw [hL, L.coordinateDeriv_comp_left w
            ((contDiff_evalPotPoly (schrodSymbolPoly n j ξ) hq).of_le (by simp)) x,
            evalPotPoly_iterDerivPotPoly w (schrodSymbolPoly n j ξ) hq x]
          simp [L, ContinuousLinearMap.smulRight_apply]
        rw [hleft, hright, evalPotPoly_scale]
        apply ContinuousLinearMap.ext_ring
        simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul, mul_one]
        ring
      · by_cases hs1 : 1 ≤ s
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs1)), evalPotPoly_scale]
          have hsum2 : (∑ j ∈ Finset.range (s + 1),
              if 2 + j ≤ s + 1 then
                (HomogeneousSymbol.sharpTerm (s + 1 - (2 + j)) (P.term 2)
                  (P.rightInverseTerms hp j)).coefficient (x, ξ)
              else 0) =
              (q_ext x : ℂ) • (P.rightInverseTerms hp (s - 1)).coefficient (x, ξ) := by
            rw [Finset.sum_eq_single (s - 1)]
            · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))]
              have hdeg0 : s + 1 - (2 + (s - 1)) = 0 := by omega
              rw [hdeg0, HomogeneousSymbol.coefficient_sharpTerm_zero]
              have hp2 : (P.term 2).coefficient (x, ξ) =
                  (q_ext x : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
                simp [P, term_divSchrodClassical_two,
                  coefficient_divSchrodOrder0_of_ne_zero _ _ x hξ]
              rw [hp2, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
            · intro j _ hj_ne
              split_ifs with hij
              · rw [HomogeneousSymbol.coefficient_sharpTerm _ _ _ hξ]
                refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
                have hne : (List.ofFn w) ≠ [] := by
                  intro hnil
                  have hlen := congrArg List.length hnil
                  simp at hlen; omega
                have hev : (fun η ↦ (P.term 2).coefficient (x, η)) =ᶠ[𝓝 ξ]
                    fun _ ↦ (q_ext x : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
                  filter_upwards [isOpen_ne.mem_nhds hξ] with η hη
                  simp [P, term_divSchrodClassical_two,
                    coefficient_divSchrodOrder0_of_ne_zero _ _ x hη]
                rw [(hev.coordinateDeriv (List.ofFn w)).self_of_nhds,
                  TauCeti.coordinateDeriv_const _ hne, Pi.zero_apply, ContinuousLinearMap.zero_comp]
              · rfl
            · intro hmem; exfalso; apply hmem; exact Finset.mem_range.mpr (by omega)
          rw [hsum2, ih (s - 1) (by omega) x hξ]
          have hmap : evalPotPoly
              ((schrodSymbolPoly n (s - 1) ξ).map fun pm ↦ ⟨pm.coeff, [] :: pm.words⟩) q_ext x =
              (q_ext x : ℂ) * evalPotPoly (schrodSymbolPoly n (s - 1) ξ) q_ext x := by
            induction schrodSymbolPoly n (s - 1) ξ with
            | nil => simp [evalPotPoly]
            | cons pm l ihl =>
              simp only [List.map_cons, evalPotPoly, List.sum_cons] at ihl ⊢
              rw [ihl]; dsimp [PotMonomial.eval]; simp [TauCeti.coordinateDeriv_nil]; ring
          rw [hmap]
          apply ContinuousLinearMap.ext_ring
          simp only [neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
            ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
          ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs1 h))]
          simp only [evalPotPoly, List.map_nil, List.sum_nil, zero_smul]
          have hsum2 : (∑ j ∈ Finset.range (s + 1),
              if 2 + j ≤ s + 1 then
                (HomogeneousSymbol.sharpTerm (s + 1 - (2 + j)) (P.term 2)
                  (P.rightInverseTerms hp j)).coefficient (x, ξ)
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs with hij
            · omega
            · rfl
          rw [hsum2, ContinuousLinearMap.comp_zero, neg_zero]

private lemma schrodSymbolPoly_bounds (n : ℕ) (ξ : CoordinateSpace n) :
    ∀ m : ℕ,
      (∀ pm ∈ schrodSymbolPoly n m ξ, pm.words.length ≤ m / 2) ∧
        (∀ pm ∈ schrodSymbolPoly n m ξ, ∀ w ∈ pm.words, w.length ≤ m - 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      simp only [schrodSymbolPoly_zero, List.mem_singleton]
      exact ⟨fun _ h ↦ by subst h; simp, fun _ h w hw ↦ by subst h; simp at hw⟩
    | succ s =>
      simp only [schrodSymbolPoly_succ, List.mem_append, List.mem_flatMap, List.mem_range]
      refine ⟨fun pm hpm ↦ ?_, fun pm hpm w hw ↦ ?_⟩
      · rcases hpm with ⟨j, hj, w₀, _, hpm₀⟩ | h2
        · simp only [scalePotPoly, List.mem_map] at hpm₀
          rcases hpm₀ with ⟨pm₀, hpm₀, rfl⟩
          have hb := (iterDerivPotPoly_bounds w₀ (schrodSymbolPoly n j ξ) (ih j hj).1
            (ih j hj).2).1 pm₀ hpm₀
          dsimp only; omega
        · split_ifs at h2 with hs1
          · simp only [scalePotPoly, List.mem_map] at h2
            rcases h2 with ⟨pm₁, ⟨pm₀, hpm₀, rfl⟩, rfl⟩
            have hb := (ih (s - 1) (by omega)).1 pm₀ hpm₀
            dsimp only [List.length_cons]; omega
          · simp at h2
      · rcases hpm with ⟨j, hj, w₀, hw₀, hpm₀⟩ | h2
        · simp only [scalePotPoly, List.mem_map] at hpm₀
          rcases hpm₀ with ⟨pm₀, hpm₀, rfl⟩
          by_cases hj2 : j < 2
          · have hlen := (iterDerivPotPoly_bounds w₀ (schrodSymbolPoly n j ξ) (ih j hj).1
              (ih j hj).2).1 pm₀ hpm₀
            have h0 : pm₀.words.length = 0 := by omega
            have hnil : pm₀.words = [] := List.length_eq_zero_iff.mp h0
            dsimp only at hw
            rw [hnil] at hw
            simp at hw
          · have hb := (iterDerivPotPoly_bounds w₀ (schrodSymbolPoly n j ξ) (ih j hj).1
              (ih j hj).2).2 pm₀ hpm₀ w hw
            have hw₀_len := allWords_length hw₀
            omega
        · split_ifs at h2 with hs1
          · simp only [scalePotPoly, List.mem_map] at h2
            rcases h2 with ⟨pm₁, ⟨pm₀, hpm₀, rfl⟩, rfl⟩
            have hmem_cons : w ∈ ([] :: pm₀.words) := hw
            rw [List.mem_cons] at hmem_cons
            rcases hmem_cons with rfl | hw'
            · simp
            · have hb := (ih (s - 1) (by omega)).2 pm₀ hpm₀ w hw'
              omega
          · simp at h2

private lemma evalPotPoly_schrodSymbolPoly_top_even {n : ℕ} {ξ : CoordinateSpace n} (hξ : ξ ≠ 0)
    (q_ext : CoordinateSpace n → ℝ) (x : CoordinateSpace n) :
    ∀ k : ℕ,
      evalPotPoly ((schrodSymbolPoly n (2 * k) ξ).filter fun pm ↦ pm.words.length = k) q_ext x =
        ((-1 : ℂ) ^ k) *
          ((q_ext x ^ k * ‖ξ‖ ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ) := by
  intro k
  induction k with
  | zero =>
    rw [Nat.mul_zero, schrodSymbolPoly_zero]
    simp [evalPotPoly, PotMonomial.eval]
  | succ k ih =>
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    have hfilt0 :
        (((List.range (2 * k + 1 + 1)).flatMap fun j ↦
          (allWords n (2 * k + 1 + 1 - j)).flatMap fun w ↦
            scalePotPoly
              ((-((-Complex.I) ^ (2 * k + 1 + 1 - j) / ((2 * k + 1 + 1 - j).factorial : ℂ)) *
                ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)) *
                (TauCeti.coordinateDeriv (A := ℝ) w (fun η ↦ ‖η‖ ^ (2 : ℝ)) ξ : ℂ))
              (iterDerivPotPoly w (schrodSymbolPoly n j ξ))).filter
          fun pm ↦ pm.words.length = k + 1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro pm hpm
      simp only [List.mem_flatMap, List.mem_range, scalePotPoly, List.mem_map] at hpm
      rcases hpm with ⟨j, hj, w, _, pm₀, hpm₀, rfl⟩
      have hb := (iterDerivPotPoly_bounds w (schrodSymbolPoly n j ξ)
        (schrodSymbolPoly_bounds n ξ j).1 (schrodSymbolPoly_bounds n ξ j).2).1 pm₀ hpm₀
      simp only [decide_eq_true_eq]; omega
    have hfilt2 :
        (schrodSymbolPoly n (2 * (k + 1)) ξ).filter (fun pm ↦ pm.words.length = k + 1) =
          scalePotPoly (-((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ))
            (((schrodSymbolPoly n (2 * k) ξ).filter fun pm ↦ pm.words.length = k).map
              fun pm ↦ ⟨pm.coeff, [] :: pm.words⟩) := by
      rw [h2k, schrodSymbolPoly_succ, List.filter_append, hfilt0, List.nil_append,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))]
      simp only [show 2 * k + 1 - 1 = 2 * k by omega, scalePotPoly, List.filter_map, List.map_map]
      congr 1
    rw [hfilt2, evalPotPoly_scale]
    have hmap : evalPotPoly
        (((schrodSymbolPoly n (2 * k) ξ).filter fun pm ↦ pm.words.length = k).map
          fun pm ↦ ⟨pm.coeff, [] :: pm.words⟩) q_ext x =
        (q_ext x : ℂ) *
          evalPotPoly ((schrodSymbolPoly n (2 * k) ξ).filter fun pm ↦ pm.words.length = k)
            q_ext x := by
      induction ((schrodSymbolPoly n (2 * k) ξ).filter fun pm ↦ pm.words.length = k) with
      | nil => simp [evalPotPoly]
      | cons pm l ihl =>
        simp only [List.map_cons, evalPotPoly, List.sum_cons] at ihl ⊢
        rw [ihl]; dsimp [PotMonomial.eval]; simp [TauCeti.coordinateDeriv_nil]; ring
    rw [hmap, ih]
    have hrpow : ‖ξ‖ ^ (-2 : ℝ) * ‖ξ‖ ^ (-(2 * (k : ℝ) + 2)) =
        ‖ξ‖ ^ (-(2 * ((k + 1 : ℕ) : ℝ) + 2)) := by
      rw [← Real.rpow_add (norm_pos_iff.mpr hξ)]
      congr 1; push_cast; ring
    calc -((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) * ((q_ext x : ℂ) *
          ((-1 : ℂ) ^ k * ((q_ext x ^ k * ‖ξ‖ ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ)))
        = ((-1 : ℂ) ^ (k + 1)) * ((q_ext x : ℂ) ^ (k + 1) *
            (((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ))) := by
          rw [pow_succ, pow_succ]; push_cast; ring
      _ = ((-1 : ℂ) ^ (k + 1)) *
            ((q_ext x ^ (k + 1) * ‖ξ‖ ^ (-(2 * ((k + 1 : ℕ) : ℝ) + 2)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, hrpow]; push_cast; rfl

private lemma iterDerivPotPoly_map_words {n : ℕ} (α : List (Fin n))
    {L₁ L₂ : List (PotMonomial n)} (hL : L₁.map PotMonomial.words = L₂.map PotMonomial.words) :
    (iterDerivPotPoly α L₁).map PotMonomial.words =
      (iterDerivPotPoly α L₂).map PotMonomial.words := by
  induction α generalizing L₁ L₂ with
  | nil => exact hL
  | cons j α ih =>
    have h1 := ih hL
    have hstep : ∀ (A B : List (PotMonomial n)),
        A.map PotMonomial.words = B.map PotMonomial.words →
          (derivPotPoly j A).map PotMonomial.words = (derivPotPoly j B).map PotMonomial.words := by
      intro A
      induction A with
      | nil => intro B hAB; cases B <;> simp at hAB ⊢
      | cons a A ihA =>
        intro B hAB
        cases B with
        | nil => simp at hAB
        | cons b B =>
          simp only [List.map_cons, List.cons.injEq] at hAB
          simp only [derivPotPoly, List.flatMap_cons, List.map_append, List.map_map,
            Function.comp_def, hAB.1]
          congr 1
          exact ihA B hAB.2
    exact hstep _ _ h1

private lemma schrodSymbolPoly_map_words (n m : ℕ) (ξ : CoordinateSpace n) :
    (schrodSymbolPoly n m ξ).map PotMonomial.words =
      (schrodSymbolPoly n m 0).map PotMonomial.words := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [schrodSymbolPoly_zero]
    | succ s =>
      simp only [schrodSymbolPoly_succ, List.map_append]
      congr 1
      · have hflat : ∀ (l : List ℕ) (f g : ℕ → List (PotMonomial n)),
            (∀ j ∈ l, (f j).map PotMonomial.words = (g j).map PotMonomial.words) →
              (l.flatMap f).map PotMonomial.words = (l.flatMap g).map PotMonomial.words := by
          intro l; induction l with
          | nil => intro _ _ _; simp
          | cons a l ihl =>
            intro f g hfg
            simp only [List.flatMap_cons, List.map_append,
              hfg a List.mem_cons_self, ihl f g fun b hb ↦ hfg b (List.mem_cons_of_mem a hb)]
        refine hflat _ _ _ fun j hj ↦ ?_
        have hj_lt : j < s + 1 := List.mem_range.1 hj
        have hflatW : ∀ (l : List (List (Fin n))) (f g : List (Fin n) → List (PotMonomial n)),
            (∀ w ∈ l, (f w).map PotMonomial.words = (g w).map PotMonomial.words) →
              (l.flatMap f).map PotMonomial.words = (l.flatMap g).map PotMonomial.words := by
          intro l; induction l with
          | nil => intro _ _ _; simp
          | cons a l ihl =>
            intro f g hfg
            simp only [List.flatMap_cons, List.map_append,
              hfg a List.mem_cons_self, ihl f g fun b hb ↦ hfg b (List.mem_cons_of_mem a hb)]
        refine hflatW _ _ _ fun w _ ↦ ?_
        simp only [scalePotPoly, List.map_map, Function.comp_def]
        exact iterDerivPotPoly_map_words w (ih j hj_lt)
      · split_ifs with hs1
        · simp only [scalePotPoly, List.map_map, Function.comp_def]
          have hih := ih (s - 1) (by omega)
          have hmap := congrArg (List.map ([] :: ·)) hih
          simpa [List.map_map, Function.comp_def] using hmap
        · rfl

private lemma filter_map_words_eq {n : ℕ} (p : List (List (Fin n)) → Bool)
    {L₁ L₂ : List (PotMonomial n)} (hL : L₁.map PotMonomial.words = L₂.map PotMonomial.words) :
    (L₁.filter fun pm ↦ p pm.words).map PotMonomial.words =
      (L₂.filter fun pm ↦ p pm.words).map PotMonomial.words := by
  induction L₁ generalizing L₂ with
  | nil => cases L₂ <;> simp at hL ⊢
  | cons a L₁ ih =>
    cases L₂ with
    | nil => simp at hL
    | cons b L₂ =>
      simp only [List.map_cons, List.cons.injEq] at hL
      simp only [List.filter_cons, hL.1]
      split_ifs
      · simp [hL.1, ih hL.2]
      · exact ih hL.2

private lemma list_prod_map_eq_fin_prod {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map f).prod = ∏ i : Fin l.length, f l[i.1] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ fun i : Fin (l.length + 1) ↦ f (a :: l)[i.1]).symm

private lemma evalPotPoly_eq_sum_of_map_words {n : ℕ}
    {L₁ L₂ : List (PotMonomial n)} (hL : L₁.map PotMonomial.words = L₂.map PotMonomial.words)
    (q_ext : CoordinateSpace n → ℝ) (x : CoordinateSpace n) :
    evalPotPoly L₁ q_ext x =
      ∑ i : Fin L₂.length,
        (L₁[i.1]?.map PotMonomial.coeff).getD 0 *
          ∏ ν : Fin (L₂[i.1]).words.length,
            (TauCeti.coordinateDeriv (A := ℝ) ((L₂[i.1]).words[ν.1]) q_ext x : ℂ) := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => simp [evalPotPoly]
    | cons _ _ => simp at hL
  | cons a L₁ ih =>
    cases L₂ with
    | nil => simp at hL
    | cons b L₂ =>
      simp only [List.map_cons, List.cons.injEq] at hL
      have ih' := ih hL.2
      change a.eval q_ext x + evalPotPoly L₁ q_ext x = _
      rw [ih']
      have hsucc := Fin.sum_univ_succ (fun i : Fin (b :: L₂).length ↦
        ((a :: L₁)[i.1]?.map PotMonomial.coeff).getD 0 *
          ∏ ν : Fin ((b :: L₂)[i.1]).words.length,
            (TauCeti.coordinateDeriv (A := ℝ) (((b :: L₂)[i.1]).words[ν.1]) q_ext x : ℂ))
      have hsucc' : (∑ i : Fin (b :: L₂).length,
          ((a :: L₁)[i.1]?.map PotMonomial.coeff).getD 0 *
            ∏ ν : Fin ((b :: L₂)[i.1]).words.length,
              (TauCeti.coordinateDeriv (A := ℝ) (((b :: L₂)[i.1]).words[ν.1]) q_ext x : ℂ)) =
          a.coeff * ∏ ν : Fin b.words.length,
              (TauCeti.coordinateDeriv (A := ℝ) (b.words[ν.1]) q_ext x : ℂ) +
            ∑ i : Fin L₂.length,
              (L₁[i.1]?.map PotMonomial.coeff).getD 0 *
                ∏ ν : Fin (L₂[i.1]).words.length,
                  (TauCeti.coordinateDeriv (A := ℝ) ((L₂[i.1]).words[ν.1]) q_ext x : ℂ) :=
        hsucc
      rw [hsucc']
      congr 1
      dsimp [PotMonomial.eval]
      congr 1
      rw [hL.1, list_prod_map_eq_fin_prod]

/-- Number of lower-order monomials in the triangular expansion of `σ_{-2k-2}(G_q)(x, ξ)`. -/
def schrodLowerMonomialCount (n k : ℕ) : ℕ :=
  ((schrodSymbolPoly n (2 * k) 0).filter fun pm ↦ pm.words.length ≤ k - 1).length

/-- Number of derivative factors in the `i`-th lower-order monomial of `σ_{-2k-2}(G_q)(x, ξ)`. -/
def schrodLowerMonomialDeg (n k : ℕ) (i : Fin (schrodLowerMonomialCount n k)) : ℕ :=
  (((schrodSymbolPoly n (2 * k) 0).filter fun pm ↦ pm.words.length ≤ k - 1)[i]).words.length

/-- Multi-index word of the `ν`-th derivative factor in the `i`-th lower-order monomial. -/
def schrodLowerMonomialWord (n k : ℕ) (i : Fin (schrodLowerMonomialCount n k))
    (ν : Fin (schrodLowerMonomialDeg n k i)) : List (Fin n) :=
  (((schrodSymbolPoly n (2 * k) 0).filter fun pm ↦ pm.words.length ≤ k - 1)[i]).words[ν]

/-- Pure-frequency scalar coefficient of the `i`-th lower-order monomial at frequency `ξ`. -/
def schrodLowerMonomialCoeff (n k : ℕ) (ξ : CoordinateSpace n)
    (i : Fin (schrodLowerMonomialCount n k)) : ℂ :=
  (((schrodSymbolPoly n (2 * k) ξ).filter fun pm ↦ pm.words.length ≤ k - 1)[i]?.map
    PotMonomial.coeff).getD 0

theorem schrodLowerMonomialDeg_le (n k : ℕ) (i : Fin (schrodLowerMonomialCount n k)) :
    schrodLowerMonomialDeg n k i ≤ k - 1 := by
  have hmem := List.getElem_mem i.2
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem schrodLowerMonomialWord_length_le (n k : ℕ) (i : Fin (schrodLowerMonomialCount n k))
    (ν : Fin (schrodLowerMonomialDeg n k i)) :
    (schrodLowerMonomialWord n k i ν).length ≤ 2 * k - 2 := by
  have hmem := List.getElem_mem i.2
  have hmem' := (List.mem_filter.mp hmem).1
  exact (schrodSymbolPoly_bounds n 0 (2 * k)).2 _ hmem' _ (List.getElem_mem ν.2)

private lemma iterDerivPotPoly_words_length_ge {n : ℕ} (α : List (Fin n)) (L : List (PotMonomial n))
    {D : ℕ} (hD : ∀ m ∈ L, D ≤ m.words.length) :
    ∀ m ∈ iterDerivPotPoly α L, D ≤ m.words.length := by
  induction α with
  | nil => exact hD
  | cons j α ih =>
    intro m hm
    simp only [iterDerivPotPoly, derivPotPoly, List.mem_flatMap, List.mem_map] at hm
    rcases hm with ⟨m₀, hm₀, ws', hws', rfl⟩
    rw [derivPotWords_length j m₀.words ws' hws']
    exact ih m₀ hm₀

private lemma iterDerivPotPoly_eq_nil_of_words_nil {n : ℕ} {α : List (Fin n)} (hα : α ≠ [])
    {L : List (PotMonomial n)} (hL : ∀ m ∈ L, m.words = []) :
    iterDerivPotPoly α L = [] := by
  induction α with
  | nil => exact absurd rfl hα
  | cons j α ih =>
    cases α with
    | nil =>
      rw [iterDerivPotPoly, iterDerivPotPoly, derivPotPoly, List.flatMap_eq_nil_iff]
      intro m hm
      simp [hL m hm, derivPotWords]
    | cons j' α' =>
      rw [iterDerivPotPoly, ih (List.cons_ne_nil j' α')]
      rfl

private lemma schrodSymbolPoly_words_nonempty (n : ℕ) (ξ : CoordinateSpace n) :
    ∀ m : ℕ, 1 ≤ m → ∀ pm ∈ schrodSymbolPoly n m ξ, 1 ≤ pm.words.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    cases m with
    | zero => omega
    | succ s =>
      simp only [schrodSymbolPoly_succ, List.mem_append, List.mem_flatMap, List.mem_range]
      intro pm hpm
      rcases hpm with ⟨j, hj, w₀, hw₀, hpm₀⟩ | h2
      · simp only [scalePotPoly, List.mem_map] at hpm₀
        rcases hpm₀ with ⟨pm₀, hpm₀, rfl⟩
        by_cases hj0 : j = 0
        · subst hj0
          have hw_ne : w₀ ≠ [] := by
            intro hnil
            have hlen := allWords_length hw₀
            simp [hnil] at hlen
          have hnil_poly := iterDerivPotPoly_eq_nil_of_words_nil hw_ne
            (L := schrodSymbolPoly n 0 ξ) (fun m hm ↦ by
              rw [schrodSymbolPoly_zero, List.mem_singleton] at hm
              subst hm; rfl)
          rw [hnil_poly] at hpm₀
          simp at hpm₀
        · exact iterDerivPotPoly_words_length_ge w₀ _ (ih j hj (by omega)) pm₀ hpm₀
      · split_ifs at h2 with hs1
        · simp only [scalePotPoly, List.mem_map] at h2
          rcases h2 with ⟨pm₁, ⟨pm₀, _, rfl⟩, rfl⟩
          simp
        · simp at h2

/-- Every lower-order monomial in the triangular expansion of `σ_{-2k-2}(G_q)(x, ξ)` ($k \ge 1$)
contains at least one derivative factor of `q`. -/
theorem schrodLowerMonomialDeg_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin (schrodLowerMonomialCount n k)) :
    1 ≤ schrodLowerMonomialDeg n k i := by
  have hmem := List.getElem_mem i.2
  exact schrodSymbolPoly_words_nonempty n 0 (2 * k) (by omega) _ (List.mem_filter.mp hmem).1

/-- For `k = 2` (order `-6`), every lower-order monomial in `σ_{-6}(G_q)(x, ξ)` is strictly linear
in the derivatives of `q`. -/
theorem schrodLowerMonomialDeg_two (n : ℕ) (i : Fin (schrodLowerMonomialCount n 2)) :
    schrodLowerMonomialDeg n 2 i = 1 := by
  have h1 := schrodLowerMonomialDeg_pos n (by omega : 1 ≤ 2) i
  have h2 := schrodLowerMonomialDeg_le n 2 i
  omega

private lemma coordinateDeriv_smul_homog {n : ℕ} (w : List (Fin n))
    {f : CoordinateSpace n → ℝ} (hf : ContDiff ℝ ∞ f)
    {t : ℝ} (ht : 0 < t) {d : ℝ} (hhom : ∀ η, f (t • η) = t ^ d * f η)
    (ξ : CoordinateSpace n) :
    TauCeti.coordinateDeriv (A := ℝ) w f (t • ξ) =
      t ^ (d - (w.length : ℝ)) * TauCeti.coordinateDeriv (A := ℝ) w f ξ := by
  induction w generalizing ξ with
  | nil => simp [TauCeti.coordinateDeriv_nil, hhom]
  | cons j w ih =>
    set g := TauCeti.coordinateDeriv (A := ℝ) w f
    have hg : ContDiff ℝ ∞ g := hf.coordinateDeriv w
    have hfun : (fun η : CoordinateSpace n ↦ g (t • η)) =
        fun η ↦ t ^ (d - (w.length : ℝ)) * g η := funext ih
    have h1 : fderiv ℝ (fun η : CoordinateSpace n ↦ g (t • η)) ξ (eVec j) =
        t * fderiv ℝ g (t • ξ) (eVec j) := by
      have hcomp := (hg.differentiable (by simp) (t • ξ)).hasFDerivAt.comp ξ
        ((hasFDerivAt_id ξ).const_smul t)
      change fderiv ℝ (g ∘ fun η : CoordinateSpace n ↦ t • η) ξ (eVec j) = _
      rw [hcomp.fderiv]
      simp [smul_eq_mul]
    have h2 : fderiv ℝ (fun η : CoordinateSpace n ↦ t ^ (d - (w.length : ℝ)) * g η) ξ (eVec j) =
        t ^ (d - (w.length : ℝ)) * fderiv ℝ g ξ (eVec j) := by
      have hmul := (hg.differentiable (by simp) ξ).hasFDerivAt.const_mul (t ^ (d - (w.length : ℝ)))
      rw [hmul.fderiv]
      simp [smul_eq_mul]
    have heq : t * fderiv ℝ g (t • ξ) (eVec j) =
        t ^ (d - (w.length : ℝ)) * fderiv ℝ g ξ (eVec j) := by
      rw [← h1, hfun, h2]
    have hpow : t⁻¹ * t ^ (d - (w.length : ℝ)) = t ^ (d - ((j :: w).length : ℝ)) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
      congr 1; simp [List.length_cons]; ring
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons]
    calc fderiv ℝ g (t • ξ) (eVec j)
        = t⁻¹ * (t * fderiv ℝ g (t • ξ) (eVec j)) := by
          rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      _ = t⁻¹ * (t ^ (d - (w.length : ℝ)) * fderiv ℝ g ξ (eVec j)) := by rw [heq]
      _ = t ^ (d - ((j :: w).length : ℝ)) * fderiv ℝ g ξ (eVec j) := by
          rw [← mul_assoc, hpow]

private lemma iterDerivPotPoly_map_coeff {n : ℕ} (α : List (Fin n)) (c : ℂ)
    {L₁ L₂ : List (PotMonomial n)}
    (hw : L₁.map PotMonomial.words = L₂.map PotMonomial.words)
    (hc : L₁.map PotMonomial.coeff = (L₂.map PotMonomial.coeff).map (c * ·)) :
    (iterDerivPotPoly α L₁).map PotMonomial.coeff =
      ((iterDerivPotPoly α L₂).map PotMonomial.coeff).map (c * ·) := by
  induction α generalizing L₁ L₂ with
  | nil => exact hc
  | cons j α ih =>
    have hw' := iterDerivPotPoly_map_words α hw
    have hc' := ih hw hc
    have hstep : ∀ (A B : List (PotMonomial n)),
        A.map PotMonomial.words = B.map PotMonomial.words →
        A.map PotMonomial.coeff = (B.map PotMonomial.coeff).map (c * ·) →
        (derivPotPoly j A).map PotMonomial.coeff =
          ((derivPotPoly j B).map PotMonomial.coeff).map (c * ·) := by
      intro A
      induction A with
      | nil => intro B hAB _; cases B <;> simp [derivPotPoly] at hAB ⊢
      | cons a A ihA =>
        intro B hAB hABc
        cases B with
        | nil => simp at hAB
        | cons b B =>
          simp only [List.map_cons, List.cons.injEq] at hAB hABc
          rw [derivPotPoly, derivPotPoly, List.flatMap_cons, List.flatMap_cons,
            List.map_append, List.map_append, List.map_append, ← derivPotPoly, ← derivPotPoly,
            ihA B hAB.2 hABc.2]
          congr 1
          simp [List.map_map, Function.comp_def, hAB.1, hABc.1]
    exact hstep _ _ hw' hc'

private lemma schrodSymbolPoly_map_coeff_smul (n : ℕ) {t : ℝ} (ht : 0 < t)
    (ξ : CoordinateSpace n) :
    ∀ m : ℕ,
      (schrodSymbolPoly n m (t • ξ)).map PotMonomial.coeff =
        ((schrodSymbolPoly n m ξ).map PotMonomial.coeff).map
          (((t ^ (-((m : ℝ) + 2)) : ℝ) : ℂ) * ·) := by
  have hnorm_neg2 : ‖t • ξ‖ ^ (-2 : ℝ) = t ^ (-2 : ℝ) * ‖ξ‖ ^ (-2 : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg ξ)]
  have hcd_norm : ContDiff ℝ ∞ (fun η : CoordinateSpace n ↦ ‖η‖ ^ (2 : ℝ)) := by
    simpa [Real.rpow_two] using
      (contDiff_id.norm_sq ℝ : ContDiff ℝ ∞ fun η : CoordinateSpace n ↦ ‖η‖ ^ 2)
  have hhom_norm : ∀ η : CoordinateSpace n, ‖t • η‖ ^ (2 : ℝ) = t ^ (2 : ℝ) * ‖η‖ ^ (2 : ℝ) :=
    fun η ↦ by rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg η)]
  have hflat_coeff : ∀ {α : Type} (l : List α) (f g : α → List (PotMonomial n)) (c : ℂ),
      (∀ a ∈ l, (f a).map PotMonomial.coeff = ((g a).map PotMonomial.coeff).map (c * ·)) →
      (l.flatMap f).map PotMonomial.coeff = ((l.flatMap g).map PotMonomial.coeff).map (c * ·) := by
    intro _ l f g c hfg
    induction l with
    | nil => simp
    | cons a l ihl =>
      simp only [List.flatMap_cons, List.map_append,
        hfg a List.mem_cons_self, ihl fun b hb ↦ hfg b (List.mem_cons_of_mem a hb)]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      simp only [schrodSymbolPoly_zero, List.map_cons, List.map_nil, hnorm_neg2,
        Complex.ofReal_mul, Nat.cast_zero, zero_add]
    | succ s =>
      simp only [schrodSymbolPoly_succ, List.map_append]
      congr 1
      · refine hflat_coeff _ _ _ _ fun j hj ↦ ?_
        have hj_lt : j < s + 1 := List.mem_range.1 hj
        refine hflat_coeff _ _ _ _ fun w hw ↦ ?_
        have hw_len : w.length = s + 1 - j := allWords_length hw
        have hw_eq : (schrodSymbolPoly n j (t • ξ)).map PotMonomial.words =
            (schrodSymbolPoly n j ξ).map PotMonomial.words :=
          (schrodSymbolPoly_map_words n j (t • ξ)).trans (schrodSymbolPoly_map_words n j ξ).symm
        have hiter := iterDerivPotPoly_map_coeff w (((t ^ (-((j : ℝ) + 2)) : ℝ) : ℂ))
          hw_eq (ih j hj_lt)
        have hderiv := coordinateDeriv_smul_homog w hcd_norm ht hhom_norm ξ
        rw [hw_len] at hderiv
        have htpow : t ^ (-2 : ℝ) * t ^ (2 - ((s + 1 - j : ℕ) : ℝ)) * t ^ (-((j : ℝ) + 2)) =
            t ^ (-(((s + 1 : ℕ) : ℝ) + 2)) := by
          rw [← Real.rpow_add ht, ← Real.rpow_add ht]
          congr 1
          have hsub : ((s + 1 - j : ℕ) : ℝ) = (s : ℝ) + 1 - (j : ℝ) := by
            rw [Nat.cast_sub (Nat.le_of_lt hj_lt)]; push_cast; ring
          rw [hsub]; push_cast; ring
        simp only [scalePotPoly, List.map_map, Function.comp_def]
        have h1 : (List.map (fun x ↦
            -((-Complex.I) ^ (s + 1 - j) / ↑(s + 1 - j).factorial) * ↑(‖t • ξ‖ ^ (-2 : ℝ)) *
              ↑(TauCeti.coordinateDeriv (A := ℝ) w (fun η ↦ ‖η‖ ^ (2 : ℝ)) (t • ξ)) * x.coeff)
            (iterDerivPotPoly w (schrodSymbolPoly n j (t • ξ)))) =
            ((iterDerivPotPoly w (schrodSymbolPoly n j (t • ξ))).map PotMonomial.coeff).map
              ((-((-Complex.I) ^ (s + 1 - j) / ↑(s + 1 - j).factorial) * ↑(‖t • ξ‖ ^ (-2 : ℝ)) *
                ↑(TauCeti.coordinateDeriv (A := ℝ) w (fun η ↦ ‖η‖ ^ (2 : ℝ)) (t • ξ))) * ·) := by
          simp [List.map_map, Function.comp_def]
        rw [h1, hiter, hnorm_neg2, hderiv]
        simp only [List.map_map, Function.comp_def]
        refine List.map_congr_left fun pm _ ↦ ?_
        have hpowC : (((t ^ (-2 : ℝ) : ℝ) : ℂ) *
            ((t ^ (2 - ((s + 1 - j : ℕ) : ℝ)) : ℝ) : ℂ) *
            ((t ^ (-((j : ℝ) + 2)) : ℝ) : ℂ)) =
            ((t ^ (-(((s + 1 : ℕ) : ℝ) + 2)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, htpow]
        calc -((-Complex.I) ^ (s + 1 - j) / ↑(s + 1 - j).factorial) *
              ↑(t ^ (-2 : ℝ) * ‖ξ‖ ^ (-2 : ℝ)) *
              ↑(t ^ (2 - ((s + 1 - j : ℕ) : ℝ)) *
                TauCeti.coordinateDeriv (A := ℝ) w (fun η ↦ ‖η‖ ^ (2 : ℝ)) ξ) *
              (↑(t ^ (-((j : ℝ) + 2))) * pm.coeff)
            = (↑(t ^ (-2 : ℝ)) * ↑(t ^ (2 - ((s + 1 - j : ℕ) : ℝ))) * ↑(t ^ (-((j : ℝ) + 2)))) *
              (-((-Complex.I) ^ (s + 1 - j) / ↑(s + 1 - j).factorial) * ↑(‖ξ‖ ^ (-2 : ℝ)) *
                ↑(TauCeti.coordinateDeriv (A := ℝ) w (fun η ↦ ‖η‖ ^ (2 : ℝ)) ξ) * pm.coeff) := by
              push_cast; ring
          _ = ↑(t ^ (-(((s + 1 : ℕ) : ℝ) + 2))) *
              (-((-Complex.I) ^ (s + 1 - j) / ↑(s + 1 - j).factorial) * ↑(‖ξ‖ ^ (-2 : ℝ)) *
                ↑(TauCeti.coordinateDeriv (A := ℝ) w (fun η ↦ ‖η‖ ^ (2 : ℝ)) ξ) * pm.coeff) := by
              rw [hpowC]
      · split_ifs with hs1
        · simp only [scalePotPoly, List.map_map, Function.comp_def]
          have h1 : (List.map (fun x ↦ -((‖t • ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) * x.coeff)
              (schrodSymbolPoly n (s - 1) (t • ξ))) =
              ((schrodSymbolPoly n (s - 1) (t • ξ)).map PotMonomial.coeff).map
                ((-((‖t • ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)) * ·) := by
            simp [List.map_map, Function.comp_def]
          rw [h1, ih (s - 1) (by omega), hnorm_neg2]
          simp only [List.map_map, Function.comp_def]
          have htpow : t ^ (-2 : ℝ) * t ^ (-(((s - 1 : ℕ) : ℝ) + 2)) =
              t ^ (-(((s + 1 : ℕ) : ℝ) + 2)) := by
            rw [← Real.rpow_add ht]
            congr 1
            rw [Nat.cast_sub hs1]; push_cast; ring
          have hpowC : (((t ^ (-2 : ℝ) : ℝ) : ℂ) * ((t ^ (-(((s - 1 : ℕ) : ℝ) + 2)) : ℝ) : ℂ)) =
              ((t ^ (-(((s + 1 : ℕ) : ℝ) + 2)) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, htpow]
          refine List.map_congr_left fun pm _ ↦ ?_
          calc -((t ^ (-2 : ℝ) * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) *
                (((t ^ (-(((s - 1 : ℕ) : ℝ) + 2)) : ℝ) : ℂ) * pm.coeff)
              = (((t ^ (-2 : ℝ) : ℝ) : ℂ) * ((t ^ (-(((s - 1 : ℕ) : ℝ) + 2)) : ℝ) : ℂ)) *
                  (-((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) * pm.coeff) := by push_cast; ring
            _ = ((t ^ (-(((s + 1 : ℕ) : ℝ) + 2)) : ℝ) : ℂ) *
                  (-((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) * pm.coeff) := by
                rw [hpowC]
        · simp

private lemma filter_map_coeff_smul {n : ℕ} (p : List (List (Fin n)) → Bool) (c : ℂ)
    {L₁ L₂ : List (PotMonomial n)}
    (hw : L₁.map PotMonomial.words = L₂.map PotMonomial.words)
    (hc : L₁.map PotMonomial.coeff = (L₂.map PotMonomial.coeff).map (c * ·)) :
    (L₁.filter fun pm ↦ p pm.words).map PotMonomial.coeff =
      ((L₂.filter fun pm ↦ p pm.words).map PotMonomial.coeff).map (c * ·) := by
  induction L₁ generalizing L₂ with
  | nil => cases L₂ <;> simp at hw ⊢
  | cons a L₁ ih =>
    cases L₂ with
    | nil => simp at hw
    | cons b L₂ =>
      simp only [List.map_cons, List.cons.injEq] at hw hc
      simp only [List.filter_cons, hw.1]
      split_ifs
      · simp [hc.1, ih hw.2 hc.2]
      · exact ih hw.2 hc.2

/-- Positive homogeneity of degree `-2k - 2` in `ξ` for each universal lower-order monomial
coefficient in the triangular expansion of `σ_{-2k-2}(G_q)(x, ξ)`. -/
theorem schrodLowerMonomialCoeff_smul (n k : ℕ) {t : ℝ} (ht : 0 < t)
    (ξ : CoordinateSpace n) (i : Fin (schrodLowerMonomialCount n k)) :
    schrodLowerMonomialCoeff n k (t • ξ) i =
      ((t ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ) * schrodLowerMonomialCoeff n k ξ i := by
  have hw : (schrodSymbolPoly n (2 * k) (t • ξ)).map PotMonomial.words =
      (schrodSymbolPoly n (2 * k) ξ).map PotMonomial.words :=
    (schrodSymbolPoly_map_words n (2 * k) (t • ξ)).trans
      (schrodSymbolPoly_map_words n (2 * k) ξ).symm
  have hc := filter_map_coeff_smul (fun ws ↦ decide (ws.length ≤ k - 1))
    (((t ^ (-(((2 * k : ℕ) : ℝ) + 2)) : ℝ) : ℂ)) hw
    (schrodSymbolPoly_map_coeff_smul n ht ξ (2 * k))
  have hget := congrArg (fun l ↦ (l[i.1]?).getD 0) hc
  simp only [List.getElem?_map, Option.map_map, Function.comp_def] at hget
  have hcast : -(((2 * k : ℕ) : ℝ) + 2) = -(2 * (k : ℝ) + 2) := by push_cast; ring
  rw [hcast] at hget
  change (((schrodSymbolPoly n (2 * k) (t • ξ)).filter fun pm ↦ pm.words.length ≤ k - 1)[i.1]?.map
      PotMonomial.coeff).getD 0 =
    ((t ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ) *
      (((schrodSymbolPoly n (2 * k) ξ).filter fun pm ↦ pm.words.length ≤ k - 1)[i.1]?.map
        PotMonomial.coeff).getD 0
  rw [hget]
  cases hopt : ((schrodSymbolPoly n (2 * k) ξ).filter fun pm ↦ pm.words.length ≤ k - 1)[i.1]? with
  | none => simp
  | some pm => simp

/-- **Triangular structure of Schrödinger Green interior symbols**
(`\label{lem:Green-symbol-triangular}`, `\eqref{eq:triangular-Green-symbol}`): for every $k \ge 1$,
the homogeneous interior symbol component of order $-2k-2$ (`j = 2 * k`) decomposes as
$(-1)^k q(x)^k \|\xi\|^{-2k-2}$ plus a universal polynomial in $\{\partial^\alpha q(x) :
|\alpha| \le 2k - 2\}$ whose monomials have degree at most $k - 1$. -/
theorem interiorSymbolCoeff_schrodingerGreen_even_eq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (q : SmoothNonnegPotential Ω) {k : ℕ} (hk : 1 ≤ k) {x ξ : CoordinateSpace n}
    (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_schrodingerGreen hΩ q) (2 * k) x ξ =
      ((-1 : ℂ) ^ k) * ((q.eval x ^ k * ‖ξ‖ ^ (-(2 * (k : ℝ) + 2)) : ℝ) : ℂ) +
        ∑ i : Fin (schrodLowerMonomialCount n k),
          schrodLowerMonomialCoeff n k ξ i *
            ∏ ν : Fin (schrodLowerMonomialDeg n k i),
              (TauCeti.coordinateDeriv (A :=
                ℝ) (schrodLowerMonomialWord n k i ν) q.eval x : ℂ) := by
  obtain ⟨η, hη, -⟩ :=
    exists_interior_cutoff_of_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  have hp := isElliptic_principal_divSchrodClassical (fun _ : CoordinateSpace n ↦ 1)
    (smoothExtPotential q η) contDiff_const (contDiff_smoothExtPotential q η)
    (fun _ ↦ one_ne_zero)
  rw [interiorSymbolCoeff_schrodingerGreen_eq_rightInverse hΩ q hx hξ (hη x rfl) hp (2 * k),
    schrod_rightInverseTerms_eq_evalPotPoly (contDiff_smoothExtPotential q η) hp (2 * k) x hξ,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  have hpart : ∀ (L : List (PotMonomial n)) (q_ext : CoordinateSpace n → ℝ),
      (∀ pm ∈ L, pm.words.length ≤ k) →
        evalPotPoly L q_ext x =
          evalPotPoly (L.filter fun pm ↦ pm.words.length = k) q_ext x +
            evalPotPoly (L.filter fun pm ↦ pm.words.length ≤ k - 1) q_ext x := by
    intro L q_ext hL
    induction L with
    | nil => simp [evalPotPoly]
    | cons pm L ih =>
      have hpm := hL pm List.mem_cons_self
      have ih' := ih fun m hm ↦ hL m (List.mem_cons_of_mem pm hm)
      simp only [evalPotPoly, List.map_cons, List.sum_cons, List.filter_cons] at ih' ⊢
      by_cases htop : pm.words.length = k
      · have hnotle : decide (pm.words.length ≤ k - 1) = false := decide_eq_false (by omega)
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (decide_eq_true htop))),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (Bool.false_ne_true (hnotle ▸ h)))]
        simp only [List.map_cons, List.sum_cons, ih', add_assoc]
      · have hle : pm.words.length ≤ k - 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (htop (of_decide_eq_true h))),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (decide_eq_true hle)))]
        simp only [List.map_cons, List.sum_cons, ih']
        ring
  rw [hpart _ _ fun pm hpm ↦ by
    simpa [Nat.mul_div_right k (by norm_num : 0 < 2)] using
      (schrodSymbolPoly_bounds n ξ (2 * k)).1 pm hpm,
    evalPotPoly_schrodSymbolPoly_top_even hξ (smoothExtPotential q η) x k,
    (smoothExtPotential_eventuallyEq q (hη x rfl)).self_of_nhds]
  congr 1
  have hwords := filter_map_words_eq (fun ws ↦ decide (ws.length ≤ k - 1))
    (schrodSymbolPoly_map_words n (2 * k) ξ)
  rw [evalPotPoly_eq_sum_of_map_words hwords]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [schrodLowerMonomialCoeff, schrodLowerMonomialDeg, schrodLowerMonomialWord]
  congr 1
  refine Finset.prod_congr rfl fun ν _ ↦ ?_
  congr 1
  exact ((smoothExtPotential_eventuallyEq q (hη x rfl)).coordinateDeriv _).self_of_nhds

end TriangularGreenSymbol

end Papers.arxiv_2605_20004
