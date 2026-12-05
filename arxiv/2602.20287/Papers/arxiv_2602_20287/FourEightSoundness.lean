module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Roque Freire, Manuel António
   Martins, "Regular non-normal modal classicalities", arXiv:2602.20287,
   https://arxiv.org/abs/2602.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20287.FourEightCalculus

/-!
# Algebraic and Global Soundness of Four-Eight Modal Logic

This module establishes algebraic soundness of `IsModalBallTheorem` and global semantic soundness
of `ModalBallProves` over `FourEightModel` under standard Lean axioms. Every theorem of
`IsModalBallTheorem` evaluates to $\top$ at every world of every $(8\text{-}4)$-model, and every
global derivation $S \vdash \varphi$ in `ModalBallProves` entails global semantic consequence
$S \vDash \varphi$ (`GlobalEntails S φ`).

## Main declarations

- `Papers.arxiv_2602_20287.compl_sup_eq_top_iff_le_of_mem_eightFourSubalg`,
  `Papers.arxiv_2602_20287.le_compl_sup_iff_inf_le_of_mem_eightFourSubalg`,
  `Papers.arxiv_2602_20287.mem_eightFourDesignated_iff_mid_le`,
  `Papers.arxiv_2602_20287.FourEightModel.satisfies_iff_mid_le`,
  `Papers.arxiv_2602_20287.sInf_mem_eightFourSubalg_cases`: Boolean subalgebra order,
  residuation, principal-filter satisfaction, and infimum characterizations in `EightFourVal`.
- `Papers.arxiv_2602_20287.IsModalBallTheorem.evalModalBall_eq_top`,
  `Papers.arxiv_2602_20287.IsModalBallTheorem.valid`: algebraic and model soundness of theorems.
- `Papers.arxiv_2602_20287.ModalBallProves.globalEntails`: global semantic soundness of
  `ModalBallProves`.

## Source correspondence

- `main.tex` (`arXiv:2602.20287v1`, Section 4
  `\label{sec:four-eight-logics}`):
  - Rules `(CLM)`–`(IN)` (lines 443–455) and Theorem 4.2 soundness direction
    (`\label{sound-complete-modal}`, lines 586–596):
    `IsModalBallTheorem.evalModalBall_eq_top`, `IsModalBallTheorem.valid`,
    `ModalBallProves.globalEntails`.

## Formalization Notes

- See `README.md#formalization-notes` and `FourEightCounterexamples.lean` for explicit countermodels
  to literal `(FC)`
  and global-premise `(IN)` in `LiteralModalProves`.
-/

public section

namespace Papers.arxiv_2602_20287

universe u w

/-! ### Subalgebra order, residuation, and principal-filter characterizations -/

section SubalgHelpers

private lemma eightFour_top_inf (x : EightFourVal) : .top ⊓ x = x :=
  top_inf_eq x

private lemma eightFour_bot_inf (x : EightFourVal) : .bot ⊓ x = .bot :=
  bot_inf_eq x

private lemma eightFour_inf_bot (x : EightFourVal) : x ⊓ .bot = .bot :=
  inf_bot_eq x

private lemma eightFour_bot_le (x : EightFourVal) : .bot ≤ x :=
  bot_le

private lemma downInterp_eightFourSubalg_mid_self (i : Fin 3) (b : Bool) :
    downInterp (eightFourSubalg i) (.mid i b) = .mid i b := by
  rw [downInterp_eightFourSubalg_mid]
  simp

@[simp] private lemma downInterp_eightFour_bot (S : CompleteSublattice EightFourVal) :
    downInterp S .bot = .bot :=
  downInterp_eq_self (by simpa [EightFourVal.bot_def] using S.bot_mem)

@[simp] private lemma downInterp_eightFour_top (S : CompleteSublattice EightFourVal) :
    downInterp S .top = .top :=
  downInterp_eq_self (by simpa [EightFourVal.top_def] using S.top_mem)

@[simp] private lemma downInterp_lat_mid_latIdx {W : Type w} (F : FourEightFrame W) (w : W)
    (b : Bool) :
    downInterp (F.lat w) (.mid (F.latIdx w) b) = .mid (F.latIdx w) b := by
  rw [← F.eightFourSubalg_latIdx w]
  exact downInterp_eightFourSubalg_mid_self _ _

theorem FourEightModel.evalModalBall_box_le {W : Type w} {Var : Type u}
    (M : FourEightModel W Var) {w u : W} (hu : (w, u) ∈ M.rel)
    (θ : ModalBallFormula Var) :
    M.evalModalBall w θ.box ≤
      downInterp (eightFourSubalg (M.toMLFrame.latIdx w)) (M.evalModalBall u θ) := by
  rw [MLModel.evalModalBall_box, ← M.toMLFrame.eightFourSubalg_latIdx w]
  exact sInf_le (Set.mem_image_of_mem _ hu)

theorem FourEightModel.le_evalModalBall_box {W : Type w} {Var : Type u}
    (M : FourEightModel W Var) (w : W) (θ : ModalBallFormula Var) {x : EightFourVal}
    (h : ∀ u : W, (w, u) ∈ M.rel →
      x ≤ downInterp (eightFourSubalg (M.toMLFrame.latIdx w)) (M.evalModalBall u θ)) :
    x ≤ M.evalModalBall w θ.box := by
  rw [MLModel.evalModalBall_box, ← M.toMLFrame.eightFourSubalg_latIdx w]
  refine le_sInf ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

theorem compl_sup_eq_top_iff_le_of_mem_eightFourSubalg {i : Fin 3} {x y : EightFourVal}
    (hx : x ∈ eightFourSubalg i) (hy : y ∈ eightFourSubalg i) :
    xᶜ ⊔ y = .top ↔ x ≤ y := by
  rw [mem_eightFourSubalg_iff] at hx hy
  rcases hx with rfl | rfl | ⟨_ | _, rfl⟩ <;>
    rcases hy with rfl | rfl | ⟨_ | _, rfl⟩ <;>
    simp [EightFourVal.le_iff]

theorem le_compl_sup_iff_inf_le_of_mem_eightFourSubalg {i : Fin 3} {a b c : EightFourVal}
    (ha : a ∈ eightFourSubalg i) (hb : b ∈ eightFourSubalg i)
    (hc : c ∈ eightFourSubalg i) :
    a ≤ bᶜ ⊔ c ↔ a ⊓ b ≤ c := by
  rw [mem_eightFourSubalg_iff] at ha hb hc
  rcases ha with rfl | rfl | ⟨_ | _, rfl⟩ <;>
    rcases hb with rfl | rfl | ⟨_ | _, rfl⟩ <;>
    rcases hc with rfl | rfl | ⟨_ | _, rfl⟩ <;>
    simp [EightFourVal.le_iff]

theorem mem_eightFourDesignated_iff_mid_le {i : Fin 3} {x : EightFourVal}
    (hx : x ∈ eightFourSubalg i) :
    x ∈ eightFourDesignated ↔ .mid i true ≤ x := by
  rw [mem_eightFourSubalg_iff] at hx
  rcases hx with rfl | rfl | ⟨_ | _, rfl⟩ <;>
    simp [mem_eightFourDesignated_iff, EightFourVal.le_iff]

theorem FourEightModel.satisfies_iff_mid_le {W : Type w} {Var : Type u}
    (M : FourEightModel W Var) (w : W) (φ : ModalBallFormula Var) :
    FourEightModel.Satisfies M w φ ↔
      .mid (M.toMLFrame.latIdx w) true ≤ M.evalModalBall w φ := by
  rw [FourEightModel.satisfies_iff]
  refine mem_eightFourDesignated_iff_mid_le ?_
  rw [M.toMLFrame.eightFourSubalg_latIdx w]
  exact M.evalModalBall_mem w φ

theorem downInterp_eightFourSubalg_eq_of_ne {i j : Fin 3} (hne : j ≠ i) {x : EightFourVal}
    (hx : x ∈ eightFourSubalg j) :
    downInterp (eightFourSubalg i) x = if x = .top then .top else .bot := by
  rw [mem_eightFourSubalg_iff] at hx
  rcases hx with rfl | rfl | ⟨b, rfl⟩
  · simp
  · simp
  · rw [downInterp_eightFourSubalg_mid i j b]
    simp [hne]

theorem sInf_mem_eightFourSubalg_cases {i : Fin 3} {s : Set EightFourVal}
    (hs : ∀ x ∈ s, x ∈ eightFourSubalg i) :
    (sInf s = .top ↔ ∀ x ∈ s, x = .top) ∧
    (sInf s = .mid i true ↔
      (∀ x ∈ s, x = .top ∨ x = .mid i true) ∧ .mid i true ∈ s) ∧
    (sInf s = .mid i false ↔
      (∀ x ∈ s, x = .top ∨ x = .mid i false) ∧ .mid i false ∈ s) := by
  refine ⟨⟨fun htop x hx ↦ ?_, fun hall ↦ ?_⟩,
    ⟨fun hmid ↦ ⟨fun x hx ↦ ?_, ?_⟩, fun ⟨hall, hmem_mid⟩ ↦ ?_⟩,
    ⟨fun hmid ↦ ⟨fun x hx ↦ ?_, ?_⟩, fun ⟨hall, hmem_mid⟩ ↦ ?_⟩⟩
  · have hle : (⊤ : EightFourVal) ≤ x := by simpa [← htop] using sInf_le hx
    simpa using top_le_iff.mp hle
  · have htop : (⊤ : EightFourVal) ≤ sInf s :=
      le_sInf fun x hx ↦ by rw [hall x hx]; exact le_rfl
    simpa using top_le_iff.mp htop
  · have hle : .mid i true ≤ x := hmid ▸ sInf_le hx
    rcases mem_eightFourSubalg_iff.mp (hs x hx) with rfl | rfl | ⟨_ | _, rfl⟩
    · simp [EightFourVal.le_iff] at hle
    · exact Or.inl rfl
    · simp [EightFourVal.le_iff] at hle
    · exact Or.inr rfl
  · by_contra hn
    have hall_top : ∀ x ∈ s, x = .top := by
      intro x hx
      have hle : .mid i true ≤ x := hmid ▸ sInf_le hx
      rcases mem_eightFourSubalg_iff.mp (hs x hx) with rfl | rfl | ⟨_ | _, rfl⟩
      · simp [EightFourVal.le_iff] at hle
      · rfl
      · simp [EightFourVal.le_iff] at hle
      · exact absurd hx hn
    have htop_le : (⊤ : EightFourVal) ≤ sInf s :=
      le_sInf fun x hx ↦ by rw [hall_top x hx]; exact le_rfl
    have htop : sInf s = .top := by simpa using top_le_iff.mp htop_le
    rw [htop] at hmid
    cases hmid
  · refine le_antisymm (sInf_le hmem_mid) (le_sInf fun x hx ↦ ?_)
    rcases hall x hx with rfl | rfl <;> simp
  · have hle : .mid i false ≤ x := hmid ▸ sInf_le hx
    rcases mem_eightFourSubalg_iff.mp (hs x hx) with rfl | rfl | ⟨_ | _, rfl⟩
    · simp [EightFourVal.le_iff] at hle
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [EightFourVal.le_iff] at hle
  · by_contra hn
    have hall_top : ∀ x ∈ s, x = .top := by
      intro x hx
      have hle : .mid i false ≤ x := hmid ▸ sInf_le hx
      rcases mem_eightFourSubalg_iff.mp (hs x hx) with rfl | rfl | ⟨_ | _, rfl⟩
      · simp [EightFourVal.le_iff] at hle
      · rfl
      · exact absurd hx hn
      · simp [EightFourVal.le_iff] at hle
    have htop_le : (⊤ : EightFourVal) ≤ sInf s :=
      le_sInf fun x hx ↦ by rw [hall_top x hx]; exact le_rfl
    have htop : sInf s = .top := by simpa using top_le_iff.mp htop_le
    rw [htop] at hmid
    cases hmid
  · refine le_antisymm (sInf_le hmem_mid) (le_sInf fun x hx ↦ ?_)
    rcases hall x hx with rfl | rfl <;> simp

end SubalgHelpers

/-! ### Algebraic soundness of `IsModalBallTheorem` and global soundness of `ModalBallProves` -/

section Soundness

variable {W : Type w} {Var : Type u}

private lemma eval_mid_filter_neg (M : FourEightModel W Var) (u : W)
    (φ : ModalBallFormula Var) (b : Bool) :
    let j := M.toMLFrame.latIdx u
    M.evalModalBall u (if b then φ.and φ.ball.neg else φ.neg.and φ.ball.neg).neg =
      if M.evalModalBall u φ = .mid j b then .mid j false
      else if M.evalModalBall u φ = .mid j (!b) then .mid j true
      else .top := by
  intro j
  have hmem_u : M.evalModalBall u φ ∈ eightFourSubalg j := by
    rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u φ
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_and_eq,
      FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_neg_eq,
      MLModel.evalModalBall_ball]
    rcases mem_eightFourSubalg_iff.mp hmem_u with h | h | ⟨_ | _, h⟩ <;>
    · rw [h]; simp
  · simp only [↓reduceIte]
    rw [FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_and_eq,
      FourEightModel.evalModalBall_neg_eq, MLModel.evalModalBall_ball]
    rcases mem_eightFourSubalg_iff.mp hmem_u with h | h | ⟨_ | _, h⟩ <;>
    · rw [h]; simp

private lemma eval_dia_mid_of_box_eq_mid (M : FourEightModel W Var) (w : W)
    (α : ModalBallFormula Var) (c b : Bool)
    (hb : M.evalModalBall w α.box = .mid (M.toMLFrame.latIdx w) c) :
    M.evalModalBall w (if b then α.and α.ball.neg else α.neg.and α.ball.neg).dia =
      .mid (M.toMLFrame.latIdx w) (b == c) := by
  classical
  let i := M.toMLFrame.latIdx w
  let β := if b then α.and α.ball.neg else α.neg.and α.ball.neg
  have hs₀_mem : ∀ x ∈ (fun u ↦ downInterp (eightFourSubalg i) (M.evalModalBall u α)) ''
      {u : W | (w, u) ∈ M.rel}, x ∈ eightFourSubalg i := by
    rintro _ ⟨u, -, rfl⟩; exact downInterp_mem _ _
  have hb' : sInf ((fun u ↦ downInterp (eightFourSubalg i) (M.evalModalBall u α)) ''
      {u : W | (w, u) ∈ M.rel}) = .mid i c := by
    have h := hb
    rw [MLModel.evalModalBall_box, ← M.toMLFrame.eightFourSubalg_latIdx w] at h
    exact h
  have hcases : (∀ x ∈ (fun u ↦ downInterp (eightFourSubalg i) (M.evalModalBall u α)) ''
        {u : W | (w, u) ∈ M.rel}, x = .top ∨ x = .mid i c) ∧
      .mid i c ∈ (fun u ↦ downInterp (eightFourSubalg i) (M.evalModalBall u α)) ''
        {u : W | (w, u) ∈ M.rel} := by
    cases c
    · exact (sInf_mem_eightFourSubalg_cases hs₀_mem).2.2.mp hb'
    · exact (sInf_mem_eightFourSubalg_cases hs₀_mem).2.1.mp hb'
  obtain ⟨hall, ⟨u₀, hu₀, hvu₀⟩⟩ := hcases
  dsimp only at hvu₀
  have hdiff : ∀ u : W, (w, u) ∈ M.rel → M.toMLFrame.latIdx u ≠ i →
      M.evalModalBall u α = .top := by
    intro u hu hne
    have hle : .mid i c ≤ downInterp (eightFourSubalg i) (M.evalModalBall u α) :=
      hb ▸ M.evalModalBall_box_le hu α
    have huα : M.evalModalBall u α ∈ eightFourSubalg (M.toMLFrame.latIdx u) := by
      rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u α
    rw [downInterp_eightFourSubalg_eq_of_ne hne huα] at hle
    split_ifs at hle with h
    · exact h
    · simp [EightFourVal.le_iff] at hle
  have hj₀ : M.toMLFrame.latIdx u₀ = i := by
    by_contra hne
    rw [hdiff u₀ hu₀ hne] at hvu₀
    simp at hvu₀
  have hu₀_mem : M.evalModalBall u₀ α ∈ eightFourSubalg i := by
    rw [← hj₀, M.toMLFrame.eightFourSubalg_latIdx u₀]; exact M.evalModalBall_mem u₀ α
  rw [downInterp_eq_self hu₀_mem] at hvu₀
  have hterm : ∀ u : W, (w, u) ∈ M.rel →
      downInterp (eightFourSubalg i) (M.evalModalBall u β.neg) =
        if M.toMLFrame.latIdx u = i ∧ M.evalModalBall u α = .mid i c
        then .mid i (!(b == c)) else .top := by
    intro u hu
    rw [eval_mid_filter_neg M u α b]
    by_cases hji : M.toMLFrame.latIdx u = i
    · have hu_mem : M.evalModalBall u α ∈ eightFourSubalg i := by
        rw [← hji, M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u α
      have hmem_s := hall _ (Set.mem_image_of_mem _ hu)
      rw [downInterp_eq_self hu_mem] at hmem_s
      rw [hji]
      rcases hmem_s with htop | hmid
      · rw [htop]; simp
      · rw [hmid]; cases b <;> cases c <;> simp
    · rw [hdiff u hu hji]
      simp [hji]
  let s := (fun u ↦ downInterp (eightFourSubalg i) (M.evalModalBall u β.neg)) ''
    {u : W | (w, u) ∈ M.rel}
  have hs_mem : ∀ x ∈ s, x ∈ eightFourSubalg i := by
    rintro _ ⟨u, -, rfl⟩; exact downInterp_mem _ _
  have hs_eq : sInf s = .mid i (!(b == c)) := by
    cases hbc : !(b == c)
    · refine (sInf_mem_eightFourSubalg_cases hs_mem).2.2.mpr ⟨?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        dsimp only; rw [hterm u hu, hbc]; split_ifs <;> simp
      · refine ⟨u₀, hu₀, ?_⟩
        dsimp only; rw [hterm u₀ hu₀, hbc]; simp [hj₀, hvu₀]
    · refine (sInf_mem_eightFourSubalg_cases hs_mem).2.1.mpr ⟨?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        dsimp only; rw [hterm u hu, hbc]; split_ifs <;> simp
      · refine ⟨u₀, hu₀, ?_⟩
        dsimp only; rw [hterm u₀ hu₀, hbc]; simp [hj₀, hvu₀]
  change M.evalModalBall w β.dia = .mid i (b == c)
  rw [FourEightModel.evalModalBall_dia_eq, MLModel.evalModalBall_box,
    ← M.toMLFrame.eightFourSubalg_latIdx w]
  change (sInf s)ᶜ = .mid i (b == c)
  rw [hs_eq]
  cases b <;> cases c <;> simp

private lemma evalModalBall_conjImp_eq_top_iff (M : FourEightModel W Var) (w : W)
    (l : List (ModalBallFormula Var)) (ψ : ModalBallFormula Var) :
    M.evalModalBall w (.conjImp l ψ) = .top ↔
      sInf ((M.evalModalBall w) '' {α | α ∈ l}) ≤ M.evalModalBall w ψ := by
  let i := M.toMLFrame.latIdx w
  have hmem : ∀ θ : ModalBallFormula Var, M.evalModalBall w θ ∈ eightFourSubalg i := fun θ ↦ by
    rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w θ
  induction l with
  | nil =>
    have hempty : {α : ModalBallFormula Var | α ∈ ([] : List (ModalBallFormula Var))} = ∅ := by
      ext; simp
    rw [ModalBallFormula.conjImp_nil, hempty, Set.image_empty, sInf_empty, EightFourVal.top_def]
    exact ⟨fun h ↦ by rw [h], fun h ↦ le_antisymm le_top h⟩
  | cons α rest ih =>
    rw [ModalBallFormula.conjImp_cons, FourEightModel.evalModalBall_imp_eq,
      compl_sup_eq_top_iff_le_of_mem_eightFourSubalg (hmem α) (hmem _)]
    have himg : (M.evalModalBall w) '' {β | β ∈ α :: rest} =
        insert (M.evalModalBall w α) ((M.evalModalBall w) '' {β | β ∈ rest}) := by
      ext x
      simp [eq_comm]
    rw [himg, sInf_insert]
    clear himg ih
    revert α
    induction rest with
    | nil =>
      intro α
      simp [ModalBallFormula.conjImp_nil]
    | cons β tl ihtl =>
      intro α
      have himg_tl : (M.evalModalBall w) '' {γ | γ ∈ β :: tl} =
          insert (M.evalModalBall w β) ((M.evalModalBall w) '' {γ | γ ∈ tl}) := by
        ext x; simp [eq_comm]
      rw [ModalBallFormula.conjImp_cons, FourEightModel.evalModalBall_imp_eq,
        le_compl_sup_iff_inf_le_of_mem_eightFourSubalg (hmem α) (hmem β) (hmem _),
        himg_tl, sInf_insert, ← inf_assoc]
      have hand : M.evalModalBall w α ⊓ M.evalModalBall w β =
          M.evalModalBall w (α.and β) := (FourEightModel.evalModalBall_and_eq M w α β).symm
      rw [hand]
      exact ihtl (α.and β)

/-- Every theorem of `IsModalBallTheorem` evaluates to $\top$ at every world of every
`FourEightModel`. -/
theorem IsModalBallTheorem.evalModalBall_eq_top {φ : ModalBallFormula Var}
    (h : IsModalBallTheorem φ) (M : FourEightModel W Var) (w : W) :
    M.evalModalBall w φ = ⊤ := by
  induction h generalizing w with
  | b4Subst Φ hΦ =>
    rw [FourEightModel.evalModalBall_substModal, hΦ.eval_eq_top (by decide),
      boolPairToEightFour_top]
  | axKModal α β =>
    let i := M.toMLFrame.latIdx w
    have hmem : ∀ θ, M.evalModalBall w θ ∈ eightFourSubalg i := fun θ ↦ by
      rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w θ
    rw [EightFourVal.top_def, FourEightModel.evalModalBall_imp_eq,
      compl_sup_eq_top_iff_le_of_mem_eightFourSubalg (hmem _) (hmem _),
      FourEightModel.evalModalBall_imp_eq,
      le_compl_sup_iff_inf_le_of_mem_eightFourSubalg (hmem _) (hmem _) (hmem _)]
    refine M.le_evalModalBall_box w β fun u hu ↦ ?_
    refine (inf_le_inf (M.evalModalBall_box_le hu (α.imp β))
      (M.evalModalBall_box_le hu α)).trans ?_
    let j := M.toMLFrame.latIdx u
    have huα : M.evalModalBall u α ∈ eightFourSubalg j := by
      rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u α
    have huβ : M.evalModalBall u β ∈ eightFourSubalg j := by
      rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u β
    have huimp : M.evalModalBall u (α.imp β) ∈ eightFourSubalg j := by
      rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u (α.imp β)
    by_cases hji : j = i
    · have huα_i : M.evalModalBall u α ∈ eightFourSubalg i := hji ▸ huα
      have huβ_i : M.evalModalBall u β ∈ eightFourSubalg i := hji ▸ huβ
      have huimp_i : M.evalModalBall u (α.imp β) ∈ eightFourSubalg i := hji ▸ huimp
      rw [downInterp_eq_self huimp_i, downInterp_eq_self huα_i, downInterp_eq_self huβ_i,
        FourEightModel.evalModalBall_imp_eq]
      rcases mem_eightFourSubalg_iff.mp huα_i with ha | ha | ⟨_ | _, ha⟩ <;>
        rcases mem_eightFourSubalg_iff.mp huβ_i with hb | hb | ⟨_ | _, hb⟩ <;>
        simp [ha, hb]
    · rw [downInterp_eightFourSubalg_eq_of_ne hji huimp,
        downInterp_eightFourSubalg_eq_of_ne hji huα,
        downInterp_eightFourSubalg_eq_of_ne hji huβ]
      split_ifs with h_imp h_a h_b <;>
        simp only [eightFour_bot_inf, eightFour_inf_bot, eightFour_top_inf,
          eightFour_bot_le, le_rfl]
      have hβ : M.evalModalBall u β = .top := by
        simpa [FourEightModel.evalModalBall_imp_eq, h_a] using h_imp
      exact absurd hβ h_b
  | ballBox α =>
    let i := M.toMLFrame.latIdx w
    have hmem : ∀ θ, M.evalModalBall w θ ∈ eightFourSubalg i := fun θ ↦ by
      rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w θ
    rw [EightFourVal.top_def, FourEightModel.evalModalBall_imp_eq,
      compl_sup_eq_top_iff_le_of_mem_eightFourSubalg (hmem _) (hmem _),
      FourEightModel.evalModalBall_and_eq, MLModel.evalModalBall_ball]
    rcases mem_eightFourSubalg_iff.mp (hmem α.box) with hb | hb | ⟨_ | _, hb⟩
    · simp [hb]
    · rw [hb]
      refine M.le_evalModalBall_box w α.ball fun u hu ↦ ?_
      have hle_u : .top ≤ downInterp (eightFourSubalg i) (M.evalModalBall u α) := by
        have hbox := M.evalModalBall_box_le hu α
        rwa [hb] at hbox
      have htop : downInterp (eightFourSubalg i) (M.evalModalBall u α) = .top := by
        simpa using top_le_iff.mp hle_u
      let j := M.toMLFrame.latIdx u
      have huα : M.evalModalBall u α ∈ eightFourSubalg j := by
        rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u α
      have hu_eq : M.evalModalBall u α = .top := by
        by_cases hji : j = i
        · have huα_i : M.evalModalBall u α ∈ eightFourSubalg i := hji ▸ huα
          rwa [downInterp_eq_self huα_i] at htop
        · rw [downInterp_eightFourSubalg_eq_of_ne hji huα] at htop
          split_ifs at htop with h; exact h
      rw [MLModel.evalModalBall_ball, hu_eq, latticeBallOp_eightFour_top]
      simp
    · simp [hb]
    · simp [hb]
  | existenceAx α =>
    let i := M.toMLFrame.latIdx w
    have hmem : ∀ θ, M.evalModalBall w θ ∈ eightFourSubalg i := fun θ ↦ by
      rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w θ
    rw [EightFourVal.top_def, FourEightModel.evalModalBall_imp_eq,
      compl_sup_eq_top_iff_le_of_mem_eightFourSubalg (hmem _) (hmem _),
      FourEightModel.evalModalBall_neg_eq, MLModel.evalModalBall_ball]
    rcases mem_eightFourSubalg_iff.mp (hmem α.box) with hb | hb | ⟨c, hb⟩
    · simp [hb]
    · simp [hb]
    · have h1 := eval_dia_mid_of_box_eq_mid M w α c true hb
      have h2 := eval_dia_mid_of_box_eq_mid M w α c false hb
      simp only [↓reduceIte] at h1
      change M.evalModalBall w (α.neg.and α.ball.neg).dia = .mid i (false == c) at h2
      rw [hb, ModalBallFormula.xor_def, FourEightModel.evalModalBall_or_eq,
        FourEightModel.evalModalBall_and_eq, FourEightModel.evalModalBall_and_eq,
        FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_neg_eq, h1, h2]
      cases c <;> simp [i]
  | falseCertainty α =>
    let i := M.toMLFrame.latIdx w
    have hmem : ∀ θ, M.evalModalBall w θ ∈ eightFourSubalg i := fun θ ↦ by
      rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w θ
    rw [EightFourVal.top_def, FourEightModel.evalModalBall_imp_eq,
      compl_sup_eq_top_iff_le_of_mem_eightFourSubalg (hmem _) (hmem _),
      FourEightModel.evalModalBall_and_eq, MLModel.evalModalBall_ball]
    have hbox_nnp : M.evalModalBall w α.neg.neg.box = M.evalModalBall w α.box := by
      rw [MLModel.evalModalBall_box, MLModel.evalModalBall_box]
      congr 1; ext x
      simp only [Set.mem_image]
      refine ⟨fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, ?_⟩⟩
      · rw [FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_neg_eq,
          EightFourVal.compl_compl_eq] at hx
        exact hx
      · rw [FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_neg_eq,
          EightFourVal.compl_compl_eq]
        exact hx
    rcases mem_eightFourSubalg_iff.mp (hmem α.box) with hb | hb | ⟨c, hb⟩
    · simp [hb]
    · simp [hb]
    · have h1 := eval_dia_mid_of_box_eq_mid M w α c true hb
      simp only [↓reduceIte] at h1
      rw [h1, FourEightModel.evalModalBall_dia_eq (α := α.neg), hbox_nnp, hb]
      cases c <;> simp [i]
  | notBallBox1 α =>
    let i := M.toMLFrame.latIdx w
    have hmem : ∀ θ, M.evalModalBall w θ ∈ eightFourSubalg i := fun θ ↦ by
      rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w θ
    rw [EightFourVal.top_def, FourEightModel.evalModalBall_imp_eq,
      compl_sup_eq_top_iff_le_of_mem_eightFourSubalg (hmem _) (hmem _),
      FourEightModel.evalModalBall_neg_eq, MLModel.evalModalBall_ball]
    rcases mem_eightFourSubalg_iff.mp (hmem α.box) with hb | hb | ⟨b, hb⟩
    · simp [hb]
    · simp [hb]
    · rw [hb]
      refine M.le_evalModalBall_box w (α.ball.imp α) fun u hu ↦ ?_
      have hle : .mid i b ≤ downInterp (eightFourSubalg i) (M.evalModalBall u α) :=
        hb ▸ M.evalModalBall_box_le hu α
      let j := M.toMLFrame.latIdx u
      have huα : M.evalModalBall u α ∈ eightFourSubalg j := by
        rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u α
      have hne_bot : M.evalModalBall u α ≠ .bot := by
        intro hbot
        rw [hbot] at hle
        simp [EightFourVal.le_iff] at hle
      have himp_top : M.evalModalBall u (α.ball.imp α) = .top := by
        rw [FourEightModel.evalModalBall_imp_eq, MLModel.evalModalBall_ball]
        rcases mem_eightFourSubalg_iff.mp huα with h | h | ⟨_ | _, h⟩
        · exact absurd h hne_bot
        · simp [h]
        · simp [h]
        · simp [h]
      rw [himp_top]
      simp
  | notBallBox2 α =>
    let i := M.toMLFrame.latIdx w
    have hmem : ∀ θ, M.evalModalBall w θ ∈ eightFourSubalg i := fun θ ↦ by
      rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w θ
    rw [EightFourVal.top_def, FourEightModel.evalModalBall_imp_eq,
      compl_sup_eq_top_iff_le_of_mem_eightFourSubalg (hmem _) (hmem _),
      FourEightModel.evalModalBall_and_eq, FourEightModel.evalModalBall_neg_eq,
      FourEightModel.evalModalBall_neg_eq, MLModel.evalModalBall_ball]
    rcases mem_eightFourSubalg_iff.mp (hmem α.box) with hb | hb | ⟨b, hb⟩
    · simp [hb]
    · simp [hb]
    · rw [hb]
      refine M.le_evalModalBall_box w (α.imp α.ball) fun u hu ↦ ?_
      have hle : .mid i b ≤ downInterp (eightFourSubalg i) (M.evalModalBall u α) :=
        hb ▸ M.evalModalBall_box_le hu α
      let j := M.toMLFrame.latIdx u
      have huα : M.evalModalBall u α ∈ eightFourSubalg j := by
        rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u α
      by_cases hji : j = i
      · have huα_i : M.evalModalBall u α ∈ eightFourSubalg i := hji ▸ huα
        rw [downInterp_eq_self huα_i] at hle
        have hu_imp : M.evalModalBall u (α.imp α.ball) ∈ eightFourSubalg i := by
          rw [← hji, M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u _
        rw [downInterp_eq_self hu_imp, FourEightModel.evalModalBall_imp_eq,
          MLModel.evalModalBall_ball]
        rcases mem_eightFourSubalg_iff.mp huα_i with h | h | ⟨c, h⟩ <;>
        · rw [h] at hle ⊢
          cases b <;> try cases c
          all_goals simp [EightFourVal.le_iff] at hle ⊢
      · rw [downInterp_eightFourSubalg_eq_of_ne hji huα] at hle
        split_ifs at hle with htop
        · have himp_top : M.evalModalBall u (α.imp α.ball) = .top := by
            rw [FourEightModel.evalModalBall_imp_eq, MLModel.evalModalBall_ball, htop]
            simp
          rw [himp_top]
          simp
        · simp [EightFourVal.le_iff] at hle
  | notBallBox3 α =>
    let i := M.toMLFrame.latIdx w
    have hmem : ∀ θ, M.evalModalBall w θ ∈ eightFourSubalg i := fun θ ↦ by
      rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w θ
    rw [EightFourVal.top_def, FourEightModel.evalModalBall_imp_eq,
      compl_sup_eq_top_iff_le_of_mem_eightFourSubalg (hmem _) (hmem _),
      FourEightModel.evalModalBall_and_eq, FourEightModel.evalModalBall_and_eq,
      FourEightModel.evalModalBall_neg_eq, MLModel.evalModalBall_ball]
    have hbox_nnp : M.evalModalBall w α.neg.neg.box = M.evalModalBall w α.box := by
      rw [MLModel.evalModalBall_box, MLModel.evalModalBall_box]
      congr 1; ext x
      simp only [Set.mem_image]
      refine ⟨fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, ?_⟩⟩
      · rw [FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_neg_eq,
          EightFourVal.compl_compl_eq] at hx
        exact hx
      · rw [FourEightModel.evalModalBall_neg_eq, FourEightModel.evalModalBall_neg_eq,
          EightFourVal.compl_compl_eq]
        exact hx
    rcases mem_eightFourSubalg_iff.mp (hmem α.box) with hb | hb | ⟨b, hb⟩
    · suffices hbot :
          M.evalModalBall w (α.ball.imp α).box ⊓ M.evalModalBall w (α.imp α.ball).box ≤ .bot by
        exact inf_le_right.trans (hbot.trans bot_le)
      by_cases hex_bot : ∃ u : W, (w, u) ∈ M.rel ∧
          downInterp (eightFourSubalg i) (M.evalModalBall u α) = .bot
      · obtain ⟨u, hu, hu_bot⟩ := hex_bot
        let j := M.toMLFrame.latIdx u
        have huα : M.evalModalBall u α ∈ eightFourSubalg j := by
          rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u α
        by_cases hji : j = i
        · have huα_i : M.evalModalBall u α ∈ eightFourSubalg i := hji ▸ huα
          rw [downInterp_eq_self huα_i] at hu_bot
          have h1 : M.evalModalBall w (α.ball.imp α).box ≤ .bot := by
            refine (M.evalModalBall_box_le hu (α.ball.imp α)).trans ?_
            have himp : M.evalModalBall u (α.ball.imp α) = .bot := by
              rw [FourEightModel.evalModalBall_imp_eq, MLModel.evalModalBall_ball, hu_bot]
              simp
            simp [himp]
          exact inf_le_left.trans h1
        · rcases mem_eightFourSubalg_iff.mp huα with h | h | ⟨c, h⟩
          · have h1 : M.evalModalBall w (α.ball.imp α).box ≤ .bot := by
              refine (M.evalModalBall_box_le hu (α.ball.imp α)).trans ?_
              have himp : M.evalModalBall u (α.ball.imp α) = .bot := by
                rw [FourEightModel.evalModalBall_imp_eq, MLModel.evalModalBall_ball, h]
                simp
              simp [himp]
            exact inf_le_left.trans h1
          · rw [h] at hu_bot; simp at hu_bot
          · have h2 : M.evalModalBall w (α.imp α.ball).box ≤ .bot := by
              refine (M.evalModalBall_box_le hu (α.imp α.ball)).trans ?_
              have himp : M.evalModalBall u (α.imp α.ball) = .mid j (!c) := by
                rw [FourEightModel.evalModalBall_imp_eq, MLModel.evalModalBall_ball, h]
                cases c <;> simp
              rw [himp, downInterp_eightFourSubalg_mid]
              simp [i, j, hji]
            exact inf_le_right.trans h2
      · have hex_t : ∃ u : W, (w, u) ∈ M.rel ∧
            downInterp (eightFourSubalg i) (M.evalModalBall u α) = .mid i true := by
          by_contra hnt
          have hge : .mid i false ≤ M.evalModalBall w α.box := by
            refine M.le_evalModalBall_box w α fun u hu ↦ ?_
            rcases mem_eightFourSubalg_iff.mp (downInterp_mem (eightFourSubalg i)
                (M.evalModalBall u α)) with h | h | ⟨_ | _, h⟩
            · exact absurd ⟨u, hu, h⟩ hex_bot
            · rw [h]; exact le_top
            · rw [h]
            · exact absurd ⟨u, hu, h⟩ hnt
          rw [hb] at hge
          simp [EightFourVal.le_iff] at hge
        have hex_f : ∃ u : W, (w, u) ∈ M.rel ∧
            downInterp (eightFourSubalg i) (M.evalModalBall u α) = .mid i false := by
          by_contra hnf
          have hge : .mid i true ≤ M.evalModalBall w α.box := by
            refine M.le_evalModalBall_box w α fun u hu ↦ ?_
            rcases mem_eightFourSubalg_iff.mp (downInterp_mem (eightFourSubalg i)
                (M.evalModalBall u α)) with h | h | ⟨_ | _, h⟩
            · exact absurd ⟨u, hu, h⟩ hex_bot
            · rw [h]; exact le_top
            · exact absurd ⟨u, hu, h⟩ hnf
            · rw [h]
          rw [hb] at hge
          simp [EightFourVal.le_iff] at hge
        obtain ⟨u₁, hu₁, hv₁⟩ := hex_t
        obtain ⟨u₂, hu₂, hv₂⟩ := hex_f
        have hj₁ : M.toMLFrame.latIdx u₁ = i := by
          by_contra hne
          have hu₁α : M.evalModalBall u₁ α ∈ eightFourSubalg (M.toMLFrame.latIdx u₁) := by
            rw [M.toMLFrame.eightFourSubalg_latIdx u₁]; exact M.evalModalBall_mem u₁ α
          rw [downInterp_eightFourSubalg_eq_of_ne hne hu₁α] at hv₁
          split_ifs at hv₁
        have hj₂ : M.toMLFrame.latIdx u₂ = i := by
          by_contra hne
          have hu₂α : M.evalModalBall u₂ α ∈ eightFourSubalg (M.toMLFrame.latIdx u₂) := by
            rw [M.toMLFrame.eightFourSubalg_latIdx u₂]; exact M.evalModalBall_mem u₂ α
          rw [downInterp_eightFourSubalg_eq_of_ne hne hu₂α] at hv₂
          split_ifs at hv₂
        have hu₁_eq : M.evalModalBall u₁ α = .mid i true := by
          have hm : M.evalModalBall u₁ α ∈ eightFourSubalg i := by
            rw [← hj₁, M.toMLFrame.eightFourSubalg_latIdx u₁]; exact M.evalModalBall_mem u₁ α
          rwa [downInterp_eq_self hm] at hv₁
        have hu₂_eq : M.evalModalBall u₂ α = .mid i false := by
          have hm : M.evalModalBall u₂ α ∈ eightFourSubalg i := by
            rw [← hj₂, M.toMLFrame.eightFourSubalg_latIdx u₂]; exact M.evalModalBall_mem u₂ α
          rwa [downInterp_eq_self hm] at hv₂
        have hle₁ : M.evalModalBall w (α.imp α.ball).box ≤ .mid i false := by
          refine (M.evalModalBall_box_le hu₁ (α.imp α.ball)).trans ?_
          have himp : M.evalModalBall u₁ (α.imp α.ball) = .mid i false := by
            rw [FourEightModel.evalModalBall_imp_eq, MLModel.evalModalBall_ball, hu₁_eq]
            simp
          rw [himp]
          simp [i]
        have hle₂ : M.evalModalBall w (α.imp α.ball).box ≤ .mid i true := by
          refine (M.evalModalBall_box_le hu₂ (α.imp α.ball)).trans ?_
          have himp : M.evalModalBall u₂ (α.imp α.ball) = .mid i true := by
            rw [FourEightModel.evalModalBall_imp_eq, MLModel.evalModalBall_ball, hu₂_eq]
            simp
          rw [himp]
          simp [i]
        have hboth : M.evalModalBall w (α.imp α.ball).box ≤ .bot := by
          simpa using le_inf hle₁ hle₂
        exact inf_le_right.trans hboth
    · rw [FourEightModel.evalModalBall_dia_eq, hbox_nnp, hb]
      simp
    · simp [hb]
  | mp _ _ ih₁ ih₂ =>
    have h1 := ih₁ w
    have h2 := ih₂ w
    rw [FourEightModel.evalModalBall_imp_eq, h2] at h1
    simpa using h1
  | introBall _ ih =>
    rw [MLModel.evalModalBall_ball, ih w]
    simp
  | introNec Γ α _ _ ih₁ ih₂ =>
    rw [EightFourVal.top_def, evalModalBall_conjImp_eq_top_iff]
    refine M.le_evalModalBall_box w α fun u hu ↦ ?_
    let i := M.toMLFrame.latIdx w
    let j := M.toMLFrame.latIdx u
    by_cases hji : j = i
    · have hle_u : sInf ((M.evalModalBall u) '' {γ | γ ∈ Γ}) ≤ M.evalModalBall u α :=
        (evalModalBall_conjImp_eq_top_iff M u Γ α).mp (by simpa using ih₂ u)
      have huα : M.evalModalBall u α ∈ eightFourSubalg i := by
        rw [← hji, M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u α
      change sInf ((M.evalModalBall w) '' {θ | θ ∈ Γ.map ModalBallFormula.box}) ≤
        downInterp (eightFourSubalg i) (M.evalModalBall u α)
      rw [downInterp_eq_self huα]
      refine (le_sInf ?_).trans hle_u
      rintro _ ⟨γ, hγ, rfl⟩
      have huγ : M.evalModalBall u γ ∈ eightFourSubalg i := by
        rw [← hji, M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u γ
      have hbox_le : M.evalModalBall w γ.box ≤ M.evalModalBall u γ := by
        have hbox := M.evalModalBall_box_le hu γ
        rwa [downInterp_eq_self huγ] at hbox
      exact (sInf_le (Set.mem_image_of_mem _ (List.mem_map_of_mem hγ))).trans hbox_le
    · by_cases hall_top : ∀ γ ∈ Γ, M.evalModalBall u γ = .top
      · have hle_u := (evalModalBall_conjImp_eq_top_iff M u
          (Γ ++ Γ.map ModalBallFormula.ball) (α.and α.ball)).mp (by simpa using ih₁ u)
        have htop_lhs : (⊤ : EightFourVal) ≤ sInf ((M.evalModalBall u) ''
            {δ | δ ∈ Γ ++ Γ.map ModalBallFormula.ball}) := by
          refine le_sInf ?_
          rintro _ ⟨δ, hδ, rfl⟩
          rcases List.mem_append.mp hδ with hγ | hball
          · rw [hall_top δ hγ]; simp
          · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hball
            rw [MLModel.evalModalBall_ball, hall_top γ hγ, latticeBallOp_eightFour_top]
            simp
        have htop_and : (⊤ : EightFourVal) ≤ M.evalModalBall u (α.and α.ball) :=
          htop_lhs.trans hle_u
        rw [FourEightModel.evalModalBall_and_eq] at htop_and
        have huα_top : M.evalModalBall u α = .top := by
          simpa using top_le_iff.mp (htop_and.trans inf_le_left)
        change sInf ((M.evalModalBall w) '' {θ | θ ∈ Γ.map ModalBallFormula.box}) ≤
          downInterp (eightFourSubalg i) (M.evalModalBall u α)
        rw [huα_top]
        simp
      · rw [not_forall] at hall_top
        obtain ⟨γ₀, hγ₀⟩ := hall_top
        rw [not_imp] at hγ₀
        have huγ₀ : M.evalModalBall u γ₀ ∈ eightFourSubalg j := by
          rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u γ₀
        have hbox_bot : M.evalModalBall w γ₀.box ≤ .bot := by
          refine (M.evalModalBall_box_le hu γ₀).trans ?_
          rw [downInterp_eightFourSubalg_eq_of_ne hji huγ₀]
          simp [hγ₀.2]
        exact (sInf_le (Set.mem_image_of_mem _ (List.mem_map_of_mem hγ₀.1))).trans
          (hbox_bot.trans bot_le)

/-- Every theorem of `IsModalBallTheorem` is valid in every `FourEightModel`. -/
theorem IsModalBallTheorem.valid {φ : ModalBallFormula Var} (h : IsModalBallTheorem φ)
    (M : FourEightModel W Var) : FourEightModel.Valid M φ := by
  rw [FourEightModel.valid_iff]
  intro w
  rw [h.evalModalBall_eq_top M w]
  simp [mem_eightFourDesignated_iff]

private lemma satisfies_conjImp_iff (M : FourEightModel W Var) (w : W)
    (l : List (ModalBallFormula Var)) (ψ : ModalBallFormula Var) :
    FourEightModel.Satisfies M w (.conjImp l ψ) ↔
      ((∀ α ∈ l, FourEightModel.Satisfies M w α) → FourEightModel.Satisfies M w ψ) := by
  let i := M.toMLFrame.latIdx w
  have hsat_imp : ∀ (θ₁ θ₂ : ModalBallFormula Var),
      FourEightModel.Satisfies M w (θ₁.imp θ₂) ↔
        (FourEightModel.Satisfies M w θ₁ → FourEightModel.Satisfies M w θ₂) := by
    intro θ₁ θ₂
    have hm₁ : M.evalModalBall w θ₁ ∈ eightFourSubalg i := by
      rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w θ₁
    have hm₂ : M.evalModalBall w θ₂ ∈ eightFourSubalg i := by
      rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w θ₂
    simp only [M.satisfies_iff_mid_le w, FourEightModel.evalModalBall_imp_eq]
    rcases mem_eightFourSubalg_iff.mp hm₁ with h₁ | h₁ | ⟨_ | _, h₁⟩ <;>
      rcases mem_eightFourSubalg_iff.mp hm₂ with h₂ | h₂ | ⟨_ | _, h₂⟩ <;>
      simp [i, h₁, h₂, EightFourVal.le_iff]
  induction l with
  | nil => simp [ModalBallFormula.conjImp_nil]
  | cons α rest ih =>
    rw [ModalBallFormula.conjImp_cons]
    refine (hsat_imp α (.conjImp rest ψ)).trans ?_
    simp only [List.mem_cons, forall_eq_or_imp, and_imp]
    exact imp_congr_right fun _ ↦ ih

/-- Global soundness of `ModalBallProves`: $S \vdash \varphi \implies S \vDash \varphi$. -/
theorem ModalBallProves.globalEntails {S : Set (ModalBallFormula Var)}
    {φ : ModalBallFormula Var} (h : ModalBallProves S φ) :
    GlobalEntails S φ := by
  rw [globalEntails_def]
  intro W M hS
  induction h with
  | hyp hm => exact hS _ hm
  | thm ht => exact ht.valid M
  | @mp α β _ _ ih₁ ih₂ =>
    rw [FourEightModel.valid_def, MLModel.validBall_def] at ih₁ ih₂ ⊢
    intro w
    rw [← FourEightModel.satisfies_def]
    let i := M.toMLFrame.latIdx w
    have h1 := (M.satisfies_iff_mid_le w (α.imp β)).mp
      ((FourEightModel.satisfies_def M w (α.imp β)).symm ▸ ih₁ w)
    have h2 := (M.satisfies_iff_mid_le w α).mp
      ((FourEightModel.satisfies_def M w α).symm ▸ ih₂ w)
    rw [M.satisfies_iff_mid_le]
    rw [FourEightModel.evalModalBall_imp_eq] at h1
    have hm₁ : M.evalModalBall w α ∈ eightFourSubalg i := by
      rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w α
    have hm₂ : M.evalModalBall w β ∈ eightFourSubalg i := by
      rw [M.toMLFrame.eightFourSubalg_latIdx w]; exact M.evalModalBall_mem w β
    rcases mem_eightFourSubalg_iff.mp hm₁ with ha | ha | ⟨_ | _, ha⟩ <;>
      rcases mem_eightFourSubalg_iff.mp hm₂ with hb | hb | ⟨_ | _, hb⟩ <;>
      simp [i, ha, hb, EightFourVal.le_iff] at h1 h2 ⊢
  | introNec Γ ψ _ _ ih₁ ih₂ =>
    rw [FourEightModel.valid_def, MLModel.validBall_def] at ih₁ ih₂ ⊢
    intro w
    rw [← FourEightModel.satisfies_def, satisfies_conjImp_iff]
    intro hbox_all
    let i := M.toMLFrame.latIdx w
    rw [M.satisfies_iff_mid_le]
    refine M.le_evalModalBall_box w ψ fun u hu ↦ ?_
    let j := M.toMLFrame.latIdx u
    by_cases hji : j = i
    · have hall_u : ∀ α ∈ Γ, FourEightModel.Satisfies M u α := by
        intro α hα
        have hle_box : .mid i true ≤ M.evalModalBall w α.box :=
          (M.satisfies_iff_mid_le w α.box).mp (hbox_all α.box (List.mem_map_of_mem hα))
        have huα : M.evalModalBall u α ∈ eightFourSubalg i := by
          rw [← hji, M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u α
        have hle_u : .mid i true ≤ M.evalModalBall u α := by
          refine hle_box.trans ?_
          have hbox := M.evalModalBall_box_le hu α
          rwa [downInterp_eq_self huα] at hbox
        rw [M.satisfies_iff_mid_le]
        simpa [j, hji] using hle_u
      have hψ_u : FourEightModel.Satisfies M u ψ :=
        (satisfies_conjImp_iff M u Γ ψ).mp
          ((FourEightModel.satisfies_def M u _).symm ▸ ih₂ u) hall_u
      have huψ : M.evalModalBall u ψ ∈ eightFourSubalg i := by
        rw [← hji, M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u ψ
      change .mid i true ≤ downInterp (eightFourSubalg i) (M.evalModalBall u ψ)
      rw [downInterp_eq_self huψ]
      simpa [j, hji] using (M.satisfies_iff_mid_le u ψ).mp hψ_u
    · have hall_top : ∀ α ∈ Γ, M.evalModalBall u α = .top := by
        intro α hα
        have hle_box : .mid i true ≤ M.evalModalBall w α.box :=
          (M.satisfies_iff_mid_le w α.box).mp (hbox_all α.box (List.mem_map_of_mem hα))
        have huα : M.evalModalBall u α ∈ eightFourSubalg j := by
          rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u α
        have hle_u : .mid i true ≤ downInterp (eightFourSubalg i) (M.evalModalBall u α) :=
          hle_box.trans (M.evalModalBall_box_le hu α)
        rw [downInterp_eightFourSubalg_eq_of_ne hji huα] at hle_u
        split_ifs at hle_u with htop
        · exact htop
        · simp [EightFourVal.le_iff] at hle_u
      have hall_ext : ∀ δ ∈ Γ ++ Γ.map ModalBallFormula.ball, FourEightModel.Satisfies M u δ := by
        intro δ hδ
        rw [FourEightModel.satisfies_iff, mem_eightFourDesignated_iff]
        rcases List.mem_append.mp hδ with hα | hball
        · rw [hall_top δ hα]; exact Or.inl rfl
        · obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hball
          rw [MLModel.evalModalBall_ball, hall_top α hα, latticeBallOp_eightFour_top]
          exact Or.inl rfl
      have hand_u : FourEightModel.Satisfies M u (ψ.and ψ.ball) :=
        (satisfies_conjImp_iff M u _ _).mp
          ((FourEightModel.satisfies_def M u _).symm ▸ ih₁ u) hall_ext
      have huψ : M.evalModalBall u ψ ∈ eightFourSubalg j := by
        rw [M.toMLFrame.eightFourSubalg_latIdx u]; exact M.evalModalBall_mem u ψ
      have hψ_top : M.evalModalBall u ψ = .top := by
        rw [M.satisfies_iff_mid_le, FourEightModel.evalModalBall_and_eq,
          MLModel.evalModalBall_ball] at hand_u
        rcases mem_eightFourSubalg_iff.mp huψ with h | h | ⟨_ | _, h⟩
        · rw [h] at hand_u; simp [EightFourVal.le_iff] at hand_u
        · exact h
        · rw [h] at hand_u; simp [EightFourVal.le_iff] at hand_u
        · rw [h] at hand_u; simp [EightFourVal.le_iff] at hand_u
      change .mid i true ≤ downInterp (eightFourSubalg i) (M.evalModalBall u ψ)
      rw [hψ_top]
      simp

end Soundness

end Papers.arxiv_2602_20287
