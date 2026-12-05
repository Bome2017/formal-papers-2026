module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran,
   "GPU-Accelerated Search and Certification of Bounded Indistinguishability in Finite Kripke
   Semantics", arXiv:2606.15437, https://arxiv.org/abs/2606.15437. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15437.Certificates
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation

/-! # Bounded Indistinguishability and the Alternating Path-Separation Family

This module formalizes Section 7 (`sec:mirage`, `main.tex:594-766`) of `arXiv:2606.15437`,
including `k`-indistinguishable pairs, reduction to biconditional minimal countermodels, the
uniform path-separation family `α_m = (□◇)^m ⊤`, and a general alternation-dichotomy lower
bound proving exact separation size `2m + 2` for every `m ≥ 1` (specializing at `m = 2` to
Proposition 5, `prop:synthmirage`).

## Main definitions

* `Papers.arxiv_2606_15437.IsKIndistinguishable`: Definition 2 (`def:mirage`, `main.tex:597-603`).
* `Papers.arxiv_2606_15437.IsSeparationSize`: exact least failing frame size `k + 1`.
* `Papers.arxiv_2606_15437.alpha`: the alternating modal family `α_m = (□◇)^m ⊤`.
* `Papers.arxiv_2606_15437.directedPathFrame`: the `N`-world directed path `0 → 1 → ... → N-1`.
* `Papers.arxiv_2606_15437.sixWorldPathCert`: the certified six-world witness
  `(2, 4, 8, 16, 32, 0)` at `w_0` (`main.tex:746`).

## Main results

* `Papers.arxiv_2606_15437.kIndistinguishable_iff_biconditional_min_countermodel` and
  `Papers.arxiv_2606_15437.kIndistinguishable_witness_certificate`: Proposition 4
  (`prop:mirage`, `main.tex:605-618`).
* `Papers.arxiv_2606_15437.path_alpha_false_iff` and
  `Papers.arxiv_2606_15437.path_separates_alpha`: Lemma 2 (`lem:pathfamily`, `main.tex:751-766`).
* `Papers.arxiv_2606_15437.alpha_indistinguishable`: exact `(2m + 1)`-indistinguishability and
  separation size `2m + 2` for all `m ≥ 1`.
* `Papers.arxiv_2606_15437.synthesized_late_separation`: Proposition 5 (`prop:synthmirage`,
  `main.tex:731-749`).
-/

public section

namespace Papers.arxiv_2606_15437

universe u v

/-! ### Definition 2 (`def:mirage`) and Proposition 4 (`prop:mirage`) -/

/-- **Definition 2 (`k`-indistinguishable pair, `def:mirage`, `main.tex:597-603`)**:
Two formulas `φ, ψ` are `k`-indistinguishable iff `F ⊨ φ ↔ ψ` on every frame of at most `k`
worlds, yet `F ⊭ φ ↔ ψ` for some frame of `k + 1` worlds. -/
def IsKIndistinguishable (k : ℕ) {Atom : Type v} (φ ψ : ModalFormula Atom) : Prop :=
  ValidUpTo .K k (φ.iff ψ) ∧ HasCountermodelOfSize .K (k + 1) (φ.iff ψ)

/-- Characterization of `IsKIndistinguishable` without unfolding the definition. -/
theorem isKIndistinguishable_iff {k : ℕ} {Atom : Type v} {φ ψ : ModalFormula Atom} :
    IsKIndistinguishable k φ ψ ↔
      ValidUpTo .K k (φ.iff ψ) ∧ HasCountermodelOfSize .K (k + 1) (φ.iff ψ) :=
  Iff.rfl

/-- Separation size of a pair `(φ, ψ)`: the least frame size `s` on which `φ ↔ ψ` fails
(`main.tex:601-602`). -/
def IsSeparationSize (s : ℕ) {Atom : Type v} (φ ψ : ModalFormula Atom) : Prop :=
  IsMinCountermodelSize .K s (φ.iff ψ)

/-- Characterization of `IsSeparationSize` without unfolding the definition. -/
theorem isSeparationSize_iff {s : ℕ} {Atom : Type v} {φ ψ : ModalFormula Atom} :
    IsSeparationSize s φ ψ ↔ IsMinCountermodelSize .K s (φ.iff ψ) :=
  Iff.rfl

/-- **Proposition 4 (Reduction to biconditional countermodels, `prop:mirage`, `main.tex:605-618`)**:
`(φ, ψ)` is `k`-indistinguishable iff `χ = φ ↔ ψ` has minimal countermodel size `k + 1` in `K`. -/
theorem kIndistinguishable_iff_biconditional_min_countermodel (k : ℕ) {Atom : Type v}
    (φ ψ : ModalFormula Atom) :
    IsKIndistinguishable k φ ψ ↔ IsMinCountermodelSize .K (k + 1) (φ.iff ψ) :=
  isKIndistinguishable_iff.trans isMinCountermodelSize_succ_iff.symm

/-- **Proposition 4, witness part (`prop:mirage`, `main.tex:609-611`)**:
Every `k`-indistinguishable pair `(φ, ψ)` admits a valid, independently verifiable
`(k + 1)`-world certificate `c` whose designated world separates `φ` and `ψ`. -/
theorem kIndistinguishable_witness_certificate {k : ℕ} {Atom : Type v}
    {φ ψ : ModalFormula Atom} (h : IsKIndistinguishable k φ ψ) :
    ∃ c : Certificate Atom,
      c.formula = φ.iff ψ ∧ c.worldCount = k + 1 ∧ c.frameClass = .K ∧
        c.IsValid ∧ checkCertificate c = true ∧
        ¬(Satisfies c.model c.world φ ↔ Satisfies c.model c.world ψ) := by
  obtain ⟨c, hcF, hcW, hcC, hcVal⟩ := exists_valid_certificate_of_countermodel h.2
  have hFail : ¬Satisfies c.model c.world (φ.iff ψ) := by
    rw [← hcF]; exact (Certificate.isValid_iff.mp hcVal).2
  rw [satisfies_iff] at hFail
  exact ⟨c, hcF, hcW, hcC, hcVal, (checkCertificate_iff_isValid c).mpr hcVal, hFail⟩

/-! ### The Alternating Family `α_m = (□◇)^m ⊤` and Uniform Path Family (`lem:pathfamily`) -/

/-- The alternating modal formula family `α_m = (□◇)^m ⊤` (`main.tex:733, 754`). -/
@[expose]
def alpha {Atom : Type v} : ℕ → ModalFormula Atom
  | 0 => .top
  | m + 1 => .box (.dia (alpha m))

/-- Exact node count `|α_m| = 2m + 1` (`main.tex:733-734`: `|α_2| = 5`, `|α_3| = 7`). -/
@[simp]
theorem nodeCount_alpha {Atom : Type v} (m : ℕ) :
    (alpha (Atom := Atom) m).nodeCount = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ k ih => simp [alpha, ih]; omega

/-- Directed path frame on `N` worlds: `0 → 1 → ... → N - 1`, with `N - 1` a dead end
(`main.tex:742, 753`). -/
@[expose]
def directedPathFrame (N : ℕ) : FinFrame N where
  rel u v := v.val = u.val + 1

/-- **Lemma 2, exact distance characterization (`lem:pathfamily`, `main.tex:751-766`)**:
On any directed path of `N` worlds, at a world `w` with `r = N - 1 - w` edges remaining to the
dead end, `α_m` is false iff `r` is odd and `r < 2m` (i.e., `r ∈ {1, 3, ..., 2m - 1}`). -/
theorem path_alpha_false_iff {Atom : Type v} (N : ℕ) (V : FinVal N Atom) (m : ℕ) (w : Fin N) :
    ¬Satisfies ⟨directedPathFrame N, V⟩ w (alpha m) ↔
      Odd (N - 1 - w.val) ∧ N - 1 - w.val < 2 * m := by
  induction m generalizing w with
  | zero =>
    simp [alpha, satisfies_top]
  | succ k ih =>
    let r := N - 1 - w.val
    change ¬Satisfies ⟨directedPathFrame N, V⟩ w (.box (.dia (alpha k))) ↔
      Odd r ∧ r < 2 * (k + 1)
    by_cases hr0 : r = 0
    · have hwLast : w.val + 1 = N := by omega
      have hSat : Satisfies ⟨directedPathFrame N, V⟩ w (.box (.dia (alpha k))) := by
        intro v hv
        have : v.val = N := by dsimp [directedPathFrame] at hv; omega
        exact absurd v.isLt (by omega)
      simp [hSat, hr0]
    · by_cases hr1 : r = 1
      · have hw1lt : w.val + 1 < N := by omega
        let w₁ : Fin N := ⟨w.val + 1, hw1lt⟩
        have hNotSat : ¬Satisfies ⟨directedPathFrame N, V⟩ w (.box (.dia (alpha k))) := by
          intro hBox
          obtain ⟨w₂, hw₂, _⟩ := hBox w₁ rfl
          have : w₂.val = N := by dsimp [directedPathFrame, w₁] at hw₂; omega
          exact absurd w₂.isLt (by omega)
        have hOdd1 : Odd 1 := ⟨0, rfl⟩
        exact iff_of_true hNotSat ⟨hr1 ▸ hOdd1, by omega⟩
      · have hr2 : 2 ≤ r := by omega
        have hw1lt : w.val + 1 < N := by omega
        have hw2lt : w.val + 2 < N := by omega
        let w₁ : Fin N := ⟨w.val + 1, hw1lt⟩
        let w₂ : Fin N := ⟨w.val + 2, hw2lt⟩
        have hStep : Satisfies ⟨directedPathFrame N, V⟩ w (.box (.dia (alpha k))) ↔
            Satisfies ⟨directedPathFrame N, V⟩ w₂ (alpha k) := by
          constructor
          · intro hBox
            obtain ⟨u, hu, hSat⟩ := hBox w₁ rfl
            have huEq : u = w₂ := Fin.ext (by dsimp [directedPathFrame, w₁, w₂] at hu ⊢; omega)
            simpa [huEq] using hSat
          · intro hSat v hv
            have hvEq : v = w₁ := Fin.ext (by dsimp [directedPathFrame, w₁] at hv ⊢; omega)
            subst hvEq
            exact ⟨w₂, rfl, hSat⟩
        rw [hStep, ih w₂]
        have hrSub : N - 1 - w₂.val = r - 2 := by dsimp [r, w₂]; omega
        rw [hrSub]
        constructor
        · rintro ⟨⟨t, ht⟩, hlt⟩
          refine ⟨⟨t + 1, by omega⟩, by omega⟩
        · rintro ⟨⟨t, ht⟩, hlt⟩
          have htPos : 1 ≤ t := by omega
          refine ⟨⟨t - 1, by omega⟩, by omega⟩

/-- **Lemma 2 (Uniform path-separation family, `lem:pathfamily`, `main.tex:751-757`)**:
For every `m ≥ 1`, the directed path on `2m + 2` worlds separates `α_m` from `α_{m+1}` at world
`0` (with `α_m` true and `α_{m+1}` false). -/
theorem path_separates_alpha {Atom : Type v} (m : ℕ) (V : FinVal (2 * m + 2) Atom) :
    Satisfies ⟨directedPathFrame (2 * m + 2), V⟩ ⟨0, by omega⟩ (alpha m) ∧
    ¬Satisfies ⟨directedPathFrame (2 * m + 2), V⟩ ⟨0, by omega⟩ (alpha (m + 1)) := by
  have h1 := path_alpha_false_iff (2 * m + 2) V m ⟨0, by omega⟩
  have h2 := path_alpha_false_iff (2 * m + 2) V (m + 1) ⟨0, by omega⟩
  constructor
  · by_contra hNot
    have ⟨_, hlt⟩ := h1.mp hNot
    dsimp only at hlt
    omega
  · apply h2.mpr
    dsimp only
    refine ⟨⟨m, by omega⟩, by omega⟩

/-! ### General Alternation-Dichotomy Lower Bound and Proposition 5 (`prop:synthmirage`) -/

private lemma alpha_antitone_step {W : Type u} {Atom : Type v} (M : KripkeModel W Atom) :
    ∀ (k : ℕ) (w : W), Satisfies M w (alpha (k + 1)) → Satisfies M w (alpha k) := by
  intro k
  induction k with
  | zero => intro _ _; trivial
  | succ k ih =>
    intro w h v hv
    obtain ⟨z, hvz, hz⟩ := h v hv
    exact ⟨z, hvz, ih z hz⟩

private lemma alpha_antitone {W : Type u} {Atom : Type v} (M : KripkeModel W Atom)
    {j k : ℕ} (hjk : j ≤ k) (w : W) (h : Satisfies M w (alpha k)) :
    Satisfies M w (alpha j) := by
  induction hjk with
  | refl => exact h
  | @step m _ ih => exact ih (alpha_antitone_step M m w h)

private lemma dia_alpha_antitone {W : Type u} {Atom : Type v} (M : KripkeModel W Atom)
    {j k : ℕ} (hjk : j ≤ k) (w : W) (h : Satisfies M w (.dia (alpha k))) :
    Satisfies M w (.dia (alpha j)) := by
  obtain ⟨v, hv, hSat⟩ := h
  exact ⟨v, hv, alpha_antitone M hjk v hSat⟩

/-- Alternation dichotomy: for every `j`, any world failing `α_j` satisfies `◇α_k` for ALL `k`,
and any world failing `◇α_j` satisfies `α_k` for ALL `k`. -/
private lemma alternation_dichotomy {W : Type u} {Atom : Type v} (M : KripkeModel W Atom) :
    ∀ j : ℕ,
      (∀ w : W, ¬Satisfies M w (alpha j) → ∀ k, Satisfies M w (.dia (alpha k))) ∧
      (∀ w : W, ¬Satisfies M w (.dia (alpha j)) → ∀ k, Satisfies M w (alpha k)) := by
  intro j
  induction j with
  | zero =>
    have hP0 : ∀ w : W, ¬Satisfies M w (alpha 0) → ∀ k, Satisfies M w (.dia (alpha k)) :=
      fun _ h => absurd trivial h
    refine ⟨hP0, fun w hw k => ?_⟩
    cases k with
    | zero => trivial
    | succ k' =>
      intro v hv
      exact absurd ⟨v, hv, trivial⟩ hw
  | succ j ih =>
    have hPj1 : ∀ w : W, ¬Satisfies M w (alpha (j + 1)) →
        ∀ k, Satisfies M w (.dia (alpha k)) := by
      intro w hw k
      rw [alpha, satisfies_box] at hw
      push Not at hw
      obtain ⟨v, hwv, hvNot⟩ := hw
      exact ⟨v, hwv, ih.2 v hvNot k⟩
    refine ⟨hPj1, fun w hw k => ?_⟩
    cases k with
    | zero => trivial
    | succ k' =>
      intro v hv
      have hvNot : ¬Satisfies M v (alpha (j + 1)) := fun hSat => hw ⟨v, hv, hSat⟩
      exact hPj1 v hvNot k'

/-- Descending chain extraction from a world in `S_m \ S_{m+1}`: produces `m + 1` worlds in
`S_i \ S_{i+1}`, `m` worlds in `D_i \ D_{i+1}`, and a dead end outside `D_0`. -/
private lemma extract_chain_clean {W : Type u} {Atom : Type v} (M : KripkeModel W Atom) :
    ∀ m : ℕ, (∃ w : W, Satisfies M w (alpha m) ∧ ¬Satisfies M w (alpha (m + 1))) →
      (∀ i ≤ m, ∃ u : W, Satisfies M u (alpha i) ∧ ¬Satisfies M u (alpha (i + 1))) ∧
      (∀ i < m, ∃ v : W, Satisfies M v (.dia (alpha i)) ∧
        ¬Satisfies M v (.dia (alpha (i + 1)))) ∧
      (∃ d : W, ¬Satisfies M d (.dia (alpha 0))) := by
  intro m
  induction m with
  | zero =>
    rintro ⟨w, hwSat, hwNot⟩
    have hwNot' := hwNot
    rw [alpha, satisfies_box] at hwNot'
    push Not at hwNot'
    obtain ⟨d, _, hd⟩ := hwNot'
    refine ⟨fun i hi => ?_, fun i hi => by omega, ⟨d, hd⟩⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    exact ⟨w, hwSat, hwNot⟩
  | succ k ih =>
    rintro ⟨w, hwSat, hwNot⟩
    have hwNot' := hwNot
    rw [alpha, satisfies_box] at hwNot'
    push Not at hwNot'
    obtain ⟨v, hwv, hvNot⟩ := hwNot'
    have hvSat : Satisfies M v (.dia (alpha k)) := hwSat v hwv
    obtain ⟨u, hvu, huSat⟩ := hvSat
    have huNot : ¬Satisfies M u (alpha (k + 1)) := fun h => hvNot ⟨u, hvu, h⟩
    obtain ⟨hU, hV, hD⟩ := ih ⟨u, huSat, huNot⟩
    refine ⟨?_, ?_, hD⟩
    · intro i hi
      by_cases hEq : i = k + 1
      · subst hEq; exact ⟨w, hwSat, hwNot⟩
      · exact hU i (by omega)
    · intro i hi
      by_cases hEq : i = k
      · subst hEq; exact ⟨v, hwSat v hwv, hvNot⟩
      · exact hV i (by omega)

/-- **Alternation lower bound**: any finite frame separating `α_m` from `α_{m+1}` must have at
least `2m + 2` worlds. -/
theorem card_ge_of_separates_alpha {W : Type u} [Fintype W] {Atom : Type v}
    (M : KripkeModel W Atom) (m : ℕ) (w₀ : W)
    (hSep : ¬Satisfies M w₀ ((alpha m).iff (alpha (m + 1)))) :
    2 * m + 2 ≤ Fintype.card W := by
  classical
  rw [satisfies_iff] at hSep
  have hEx : ∃ w : W, Satisfies M w (alpha m) ∧ ¬Satisfies M w (alpha (m + 1)) := by
    refine ⟨w₀, ?_⟩
    by_cases hm : Satisfies M w₀ (alpha m)
    · exact ⟨hm, fun hm1 => hSep ⟨fun _ => hm1, fun _ => hm⟩⟩
    · exfalso
      exact hSep ⟨fun h => absurd h hm, fun h => absurd (alpha_antitone_step M m w₀ h) hm⟩
  obtain ⟨hU, hV, ⟨d, hd⟩⟩ := extract_chain_clean M m hEx
  choose u huSat huNot using hU
  choose v hvSat hvNot using hV
  let f : Fin (2 * m + 2) → W := fun idx =>
    if h1 : idx.val ≤ m then u idx.val h1
    else if h2 : idx.val < 2 * m + 1 then v (idx.val - (m + 1)) (by omega)
    else d
  have hInj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    by_contra hne
    have hU_not_top : ∀ (i : ℕ) (hi : i ≤ m), ¬Satisfies M (u i hi) (alpha (m + 1)) :=
      fun i hi hTop => huNot i hi (alpha_antitone M (by omega) _ hTop)
    have hV_top : ∀ (j : ℕ) (hj : j < m), Satisfies M (v j hj) (alpha (m + 1)) :=
      fun j hj => (alternation_dichotomy M (j + 1)).2 _ (hvNot j hj) (m + 1)
    have hD_top : Satisfies M d (alpha (m + 1)) :=
      (alternation_dichotomy M 0).2 d hd (m + 1)
    dsimp only [f] at hab
    by_cases ha1 : a.val ≤ m
    · by_cases hb1 : b.val ≤ m
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hSat := huSat b.val hb1
          rw [← hab] at hSat
          exact huNot a.val ha1 (alpha_antitone M (by omega) _ hSat)
        · have hSat := huSat a.val ha1
          rw [hab] at hSat
          exact huNot b.val hb1 (alpha_antitone M (by omega) _ hSat)
      · by_cases hb2 : b.val < 2 * m + 1
        · simp only [ha1, hb1, hb2, ↓reduceDIte] at hab
          exact hU_not_top a.val ha1 (hab ▸ hV_top _ _)
        · simp only [ha1, hb1, hb2, ↓reduceDIte] at hab
          exact hU_not_top a.val ha1 (hab ▸ hD_top)
    · by_cases ha2 : a.val < 2 * m + 1
      · by_cases hb1 : b.val ≤ m
        · simp only [ha1, ha2, hb1, ↓reduceDIte] at hab
          exact hU_not_top b.val hb1 (hab.symm ▸ hV_top _ _)
        · by_cases hb2 : b.val < 2 * m + 1
          · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hSat := hvSat (b.val - (m + 1)) (by omega)
              rw [← hab] at hSat
              exact hvNot (a.val - (m + 1)) (by omega) (dia_alpha_antitone M (by omega) _ hSat)
            · have hSat := hvSat (a.val - (m + 1)) (by omega)
              rw [hab] at hSat
              exact hvNot (b.val - (m + 1)) (by omega) (dia_alpha_antitone M (by omega) _ hSat)
          · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
            have hSat := hvSat (a.val - (m + 1)) (by omega)
            rw [hab] at hSat
            exact hd (dia_alpha_antitone M (Nat.zero_le _) d hSat)
      · by_cases hb1 : b.val ≤ m
        · simp only [ha1, ha2, hb1, ↓reduceDIte] at hab
          exact hU_not_top b.val hb1 (hab.symm ▸ hD_top)
        · by_cases hb2 : b.val < 2 * m + 1
          · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
            have hSat := hvSat (b.val - (m + 1)) (by omega)
            rw [← hab] at hSat
            exact hd (dia_alpha_antitone M (Nat.zero_le _) d hSat)
          · omega
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hInj

/-- **Generalized separation theorem for the alternating family**:
For every `m ≥ 1`, `α_m` and `α_{m+1}` agree on every frame of at most `2m + 1` worlds and are
separated by the `(2m + 2)`-world directed path, hence `(2m + 1)`-indistinguishable with exact
separation size `2m + 2`. -/
theorem alpha_indistinguishable {Atom : Type v} (m : ℕ) :
    IsKIndistinguishable (2 * m + 1) (alpha (Atom := Atom) m) (alpha (Atom := Atom) (m + 1)) ∧
    IsSeparationSize (2 * m + 2) (alpha (Atom := Atom) m) (alpha (Atom := Atom) (m + 1)) := by
  have hValid : ValidUpTo .K (2 * m + 1) ((alpha (Atom := Atom) m).iff (alpha (m + 1))) := by
    rw [validUpTo_iff]
    intro n hn F _
    rw [frameValid_iff]
    intro V w
    by_contra hFail
    have hGe := card_ge_of_separates_alpha ⟨F, V⟩ m w hFail
    rw [Fintype.card_fin] at hGe
    omega
  have hSep : HasCountermodelOfSize .K (2 * m + 2)
      ((alpha (Atom := Atom) m).iff (alpha (m + 1))) := by
    rw [hasCountermodelOfSize_iff]
    refine ⟨directedPathFrame (2 * m + 2), trivial, fun _ _ => False, ⟨0, by omega⟩, ?_⟩
    rw [satisfies_iff]
    intro hIff
    have ⟨hT, hF⟩ := path_separates_alpha m (fun (_ : Fin (2 * m + 2)) (_ : Atom) => False)
    exact hF (hIff.mp hT)
  have hInd : IsKIndistinguishable (2 * m + 1) (alpha (Atom := Atom) m) (alpha (m + 1)) :=
    isKIndistinguishable_iff.mpr ⟨hValid, hSep⟩
  exact ⟨hInd, (kIndistinguishable_iff_biconditional_min_countermodel (2 * m + 1) _ _).mp hInd⟩

/-- The concrete six-world path certificate emitted in Proposition 5 (`main.tex:745-747`):
successor masks `(2, 4, 8, 16, 32, 0)` and falsifying world `w_0 = 0`. -/
@[expose]
def sixWorldPathCert {Atom : Type v} : Certificate Atom where
  formula := (alpha 2).iff (alpha 3)
  worldCount := 6
  succ := ![2, 4, 8, 16, 32, 0]
  val := fun _ => 0
  world := 0
  frameClass := .K

/-- The six-world path certificate's successor masks decode to `directedPathFrame 6`. -/
theorem sixWorldPathCert_frame_eq {Atom : Type v} :
    (sixWorldPathCert (Atom := Atom)).frame = directedPathFrame 6 := by
  have hAll : ∀ u v : Fin 6,
      ((![2, 4, 8, 16, 32, 0] : Fin 6 → ℕ) u).testBit v.val = true ↔ v.val = u.val + 1 := by
    decide
  ext u v
  exact hAll u v

/-- The concrete six-world path certificate `(2, 4, 8, 16, 32, 0)` at `w_0` is valid and
accepted by the independent recursive checker (`main.tex:745-747`). -/
theorem sixWorldPathCert_valid {Atom : Type v} :
    (sixWorldPathCert (Atom := Atom)).IsValid ∧
    checkCertificate (sixWorldPathCert (Atom := Atom)) = true := by
  have hValid : (sixWorldPathCert (Atom := Atom)).IsValid := by
    rw [Certificate.isValid_iff]
    refine ⟨trivial, ?_⟩
    have hFrame : (sixWorldPathCert (Atom := Atom)).frame = directedPathFrame 6 :=
      sixWorldPathCert_frame_eq
    have hMod : (sixWorldPathCert (Atom := Atom)).model =
        ⟨directedPathFrame 6, fun _ _ => False⟩ := by
      ext u v
      · exact iff_of_eq (congrFun (congrFun (congrArg KripkeFrame.rel hFrame) u) v)
      · rw [Certificate.model_val]
        simp [sixWorldPathCert]
    rw [hMod]
    change ¬Satisfies ⟨directedPathFrame 6, fun _ _ => False⟩ ⟨0, by omega⟩
      ((alpha 2).iff (alpha 3))
    rw [satisfies_iff]
    intro hIff
    have ⟨hT, hF⟩ := path_separates_alpha 2 (fun (_ : Fin 6) (_ : Atom) => False)
    exact hF (hIff.mp hT)
  exact ⟨hValid, (checkCertificate_iff_isValid _).mpr hValid⟩

/-- **Proposition 5 (Synthesized late separation, `prop:synthmirage`, `main.tex:731-749`)**:
`α_2` and `α_3`, of five and seven nodes respectively, agree on every Kripke frame of at most
five worlds and are separated by the certified six-world directed path `(2, 4, 8, 16, 32, 0)`
at world `0`. Hence they are `5`-indistinguishable and their separation size is exactly `6`. -/
theorem synthesized_late_separation {Atom : Type v} :
    (alpha (Atom := Atom) 2).nodeCount = 5 ∧
    (alpha (Atom := Atom) 3).nodeCount = 7 ∧
    IsKIndistinguishable 5 (alpha (Atom := Atom) 2) (alpha (Atom := Atom) 3) ∧
    IsSeparationSize 6 (alpha (Atom := Atom) 2) (alpha (Atom := Atom) 3) ∧
    (sixWorldPathCert (Atom := Atom)).IsValid ∧
    checkCertificate (sixWorldPathCert (Atom := Atom)) = true := by
  obtain ⟨hInd, hSep⟩ := alpha_indistinguishable (Atom := Atom) 2
  obtain ⟨hCert, hChk⟩ := sixWorldPathCert_valid (Atom := Atom)
  exact ⟨rfl, rfl, hInd, hSep, hCert, hChk⟩

end Papers.arxiv_2606_15437
