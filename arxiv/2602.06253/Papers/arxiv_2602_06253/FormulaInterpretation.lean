module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Becker, Anupam Das, Sonia Marin,
   Paaras Padhiar, "The proof theory and semantics of second-order (intuitionistic) tense
   logic", arXiv:2602.06253 (v1), https://arxiv.org/abs/2602.06253. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06253.AxiomaticsProps
public import Papers.arxiv_2602_06253.Polytrees
import Mathlib.Data.Finset.Sort

/-!
# Formula Interpretation for Polytree Sequents

Formalizes Section 7.1 (formula interpretations, `def:left-interpretation`,
`def:rigth-interpretation`, `def:classical-interpretation`, `def:intuitionistic-interpretation`,
Facts `obs:lfm-weaken`/`obs:weaken`, and polytree component splitting) of `arXiv:2602.06253v1`:
- finite conjunctions/disjunctions (`bigAnd`, `bigOr`) and polytree component excision
  (`relWithout`, `relComponent`);
- left, right, classical, and intuitionistic formula interpretations (`lfm`, `rfm`, `cfm`, `ifm`)
  along with closedness, propositional-symbol bounds, weakening, and component splitting.
-/

namespace Papers.arxiv_2602_06253

public section

/-! ### Finite Conjunctions/Disjunctions and Polytree Components (Section 7.2) -/

/-- Finite conjunction over a list of formulas (with `bigAnd [] = ⊤`). -/
@[expose] public def bigAnd : List Formula → Formula
  | [] => .top
  | A :: L => A.and (bigAnd L)

@[simp] theorem bigAnd_nil : bigAnd [] = .top := rfl
@[simp] theorem bigAnd_cons (A : Formula) (L : List Formula) :
    bigAnd (A :: L) = A.and (bigAnd L) := rfl

theorem isClosed_bigAnd {L : List Formula} (h : ∀ A ∈ L, A.IsClosed) : (bigAnd L).IsClosed := by
  induction L with
  | nil => exact Formula.isClosed_top
  | cons A L ih =>
    exact Formula.isClosed_and (h A List.mem_cons_self)
      (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

theorem propSyms_bigAnd {L : List Formula} {P : ℕ} :
    P ∈ (bigAnd L).propSyms ↔ ∃ A ∈ L, P ∈ A.propSyms := by
  induction L with
  | nil => simp
  | cons A L ih => simp [Formula.propSyms_and, ih]

theorem ikt2_bigAnd_mem {L : List Formula} (hL : ∀ B ∈ L, B.IsClosed) {A : Formula} (hA : A ∈ L) :
    IKt2Provable ((bigAnd L).imp A) := by
  induction L with
  | nil => simp at hA
  | cons B L ih =>
    have hL' : ∀ C ∈ L, C.IsClosed := fun C hC => hL C (List.mem_cons_of_mem _ hC)
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact ikt2_and_elim_l (hL A List.mem_cons_self) (isClosed_bigAnd hL')
    · exact ikt2_imp_trans (ikt2_and_elim_r (hL B List.mem_cons_self) (isClosed_bigAnd hL'))
        (ih hL' hA')

theorem ikt2_imp_bigAnd {G : Formula} (hG : G.IsClosed) {L : List Formula}
    (hL : ∀ A ∈ L, A.IsClosed) (h : ∀ A ∈ L, IKt2Provable (G.imp A)) :
    IKt2Provable (G.imp (bigAnd L)) := by
  induction L with
  | nil => exact ikt2_imp_top hG
  | cons A L ih =>
    exact ikt2_and_intro_imp (h A List.mem_cons_self)
      (ih (fun B hB => hL B (List.mem_cons_of_mem _ hB))
          (fun B hB => h B (List.mem_cons_of_mem _ hB)))

theorem ikt2_bigAnd_perm {L₁ L₂ : List Formula} (hp : List.Perm L₁ L₂)
    (hL : ∀ A ∈ L₁, A.IsClosed) : IKt2Provable ((bigAnd L₁).iff (bigAnd L₂)) :=
  have hL₂ : ∀ A ∈ L₂, A.IsClosed := fun A hA => hL A (hp.symm.mem_iff.mp hA)
  ikt2_iff_intro
    (ikt2_imp_bigAnd (isClosed_bigAnd hL) hL₂ fun _ hA =>
      ikt2_bigAnd_mem hL (hp.symm.mem_iff.mp hA))
    (ikt2_imp_bigAnd (isClosed_bigAnd hL₂) hL fun _ hA =>
      ikt2_bigAnd_mem hL₂ (hp.mem_iff.mp hA))

theorem ikt2_bigAnd_map_iff {α : Type*} {L : List α} {f g : α → Formula}
    (h : ∀ x ∈ L, (f x).IsClosed ∧ (g x).IsClosed ∧ IKt2Provable ((f x).iff (g x))) :
    IKt2Provable ((bigAnd (L.map f)).iff (bigAnd (L.map g))) := by
  induction L with
  | nil => exact ikt2_iff_refl Formula.isClosed_top
  | cons x L ih =>
    exact ikt2_iff_and_congr (h x List.mem_cons_self).2.2
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Finite disjunction over a list of formulas (with `bigOr [] = ⊥`). -/
@[expose] public def bigOr : List Formula → Formula
  | [] => .bot
  | A :: L => A.or (bigOr L)

@[simp] theorem bigOr_nil : bigOr [] = .bot := rfl
@[simp] theorem bigOr_cons (A : Formula) (L : List Formula) :
    bigOr (A :: L) = A.or (bigOr L) := rfl

theorem isClosed_bigOr {L : List Formula} (h : ∀ A ∈ L, A.IsClosed) : (bigOr L).IsClosed := by
  induction L with
  | nil => exact Formula.isClosed_bot
  | cons A L ih =>
    exact Formula.isClosed_or (h A List.mem_cons_self)
      (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

theorem propSyms_bigOr {L : List Formula} {P : ℕ} :
    P ∈ (bigOr L).propSyms ↔ ∃ A ∈ L, P ∈ A.propSyms := by
  induction L with
  | nil => simp
  | cons A L ih => simp [Formula.propSyms_or, ih]

theorem ikt2_mem_bigOr {L : List Formula} (hL : ∀ B ∈ L, B.IsClosed) {A : Formula} (hA : A ∈ L) :
    IKt2Provable (A.imp (bigOr L)) := by
  induction L with
  | nil => simp at hA
  | cons B L ih =>
    have hL' : ∀ C ∈ L, C.IsClosed := fun C hC => hL C (List.mem_cons_of_mem _ hC)
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact ikt2_or_intro_l (hL A List.mem_cons_self) (isClosed_bigOr hL')
    · exact ikt2_imp_trans (ih hL' hA')
        (ikt2_or_intro_r (hL B List.mem_cons_self) (isClosed_bigOr hL'))

theorem ikt2_bigOr_imp {G : Formula} (hG : G.IsClosed) {L : List Formula}
    (hL : ∀ A ∈ L, A.IsClosed) (h : ∀ A ∈ L, IKt2Provable (A.imp G)) :
    IKt2Provable ((bigOr L).imp G) := by
  induction L with
  | nil => exact ikt2_bot_elim hG
  | cons A L ih =>
    exact ikt2_or_elim_imp (h A List.mem_cons_self)
      (ih (fun B hB => hL B (List.mem_cons_of_mem _ hB))
          (fun B hB => h B (List.mem_cons_of_mem _ hB)))

theorem ikt2_bigOr_perm {L₁ L₂ : List Formula} (hp : List.Perm L₁ L₂)
    (hL : ∀ A ∈ L₁, A.IsClosed) : IKt2Provable ((bigOr L₁).iff (bigOr L₂)) :=
  have hL₂ : ∀ A ∈ L₂, A.IsClosed := fun A hA => hL A (hp.symm.mem_iff.mp hA)
  ikt2_iff_intro
    (ikt2_bigOr_imp (isClosed_bigOr hL₂) hL fun _ hA => ikt2_mem_bigOr hL₂ (hp.mem_iff.mp hA))
    (ikt2_bigOr_imp (isClosed_bigOr hL) hL₂ fun _ hA => ikt2_mem_bigOr hL (hp.symm.mem_iff.mp hA))

/-- Remove both directions of the edge between `u` and `v` from `R`. -/
def relWithout (R : RelCtx) (u v : WorldSym) : RelCtx := (R.erase ⟨u, v⟩).erase ⟨v, u⟩

/-- The connected component `R|_{u v}` of `u` after removing the edge between `u` and `v`. -/
noncomputable def relComponent (R : RelCtx) (u v : WorldSym) : RelCtx :=
  @Finset.filter RelAtom (fun a => Connected (relWithout R u v) a.src u)
    (Classical.decPred _) (relWithout R u v)

@[simp] theorem mem_relWithout {R : RelCtx} {u v : WorldSym} {a : RelAtom} :
    a ∈ relWithout R u v ↔ a ∈ R ∧ a ≠ ⟨u, v⟩ ∧ a ≠ ⟨v, u⟩ := by
  simp only [relWithout, Finset.mem_erase, ne_eq]; tauto

theorem relWithout_comm (R : RelCtx) (u v : WorldSym) : relWithout R u v = relWithout R v u := by
  ext a; simp only [mem_relWithout]; tauto

theorem relWithout_subset (R : RelCtx) (u v : WorldSym) : relWithout R u v ⊆ R :=
  fun _ ha => (mem_relWithout.mp ha).1

theorem relWithout_mono {R₁ R₂ : RelCtx} (h : R₁ ⊆ R₂) (u v : WorldSym) :
    relWithout R₁ u v ⊆ relWithout R₂ u v := fun _ ha =>
  let ⟨h1, h2, h3⟩ := mem_relWithout.mp ha; mem_relWithout.mpr ⟨h h1, h2, h3⟩

@[simp] theorem mem_relComponent {R : RelCtx} {u v : WorldSym} {a : RelAtom} :
    a ∈ relComponent R u v ↔ a ∈ relWithout R u v ∧ Connected (relWithout R u v) a.src u := by
  rw [relComponent, @Finset.mem_filter _ _ (Classical.decPred _)]

theorem relComponent_subset (R : RelCtx) (u v : WorldSym) :
    relComponent R u v ⊆ relWithout R u v := fun _ ha => (mem_relComponent.mp ha).1

theorem relComponent_subset_rel (R : RelCtx) (u v : WorldSym) : relComponent R u v ⊆ R :=
  (relComponent_subset R u v).trans (relWithout_subset R u v)

theorem card_relComponent_lt {R : RelCtx} {u v : WorldSym} (h : ⟨u, v⟩ ∈ R ∨ ⟨v, u⟩ ∈ R) :
    (relComponent R v u).card < R.card := by
  refine lt_of_le_of_lt (Finset.card_le_card (relComponent_subset R v u)) (Finset.card_lt_card ?_)
  rw [Finset.ssubset_iff_of_subset (relWithout_subset R v u)]
  exact h.elim (fun hm => ⟨⟨u, v⟩, hm, fun h => (mem_relWithout.mp h).2.2 rfl⟩)
    fun hm => ⟨⟨v, u⟩, hm, fun h => (mem_relWithout.mp h).2.1 rfl⟩

theorem connected_erase_cases {R : RelCtx} (a : RelAtom) {x y : WorldSym}
    (h : Connected R x y) :
    Connected (R.erase a) x y ∨
      (Connected (R.erase a) x a.src ∧ Connected (R.erase a) a.dst y) ∨
      (Connected (R.erase a) x a.dst ∧ Connected (R.erase a) a.src y) := by
  induction h with
  | rel p q hpq =>
    by_cases heq : (⟨p, q⟩ : RelAtom) = a
    · subst heq; exact Or.inr (Or.inl ⟨Connected.refl _ _, Connected.refl _ _⟩)
    · exact Or.inl (Connected.rel (Finset.mem_erase.mpr ⟨heq, hpq⟩))
  | refl z => exact Or.inl (Connected.refl _ z)
  | symm _ _ _ ih =>
    rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨h2.symm, h1.symm⟩)
    · exact Or.inr (Or.inl ⟨h2.symm, h1.symm⟩)
  | trans _ _ _ _ _ ih1 ih2 =>
    rcases ih1 with h1 | ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases ih2 with h2 | ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (Or.inl ⟨h1.trans a2, b2⟩)
    · exact Or.inr (Or.inr ⟨h1.trans a2, b2⟩)
    · exact Or.inr (Or.inl ⟨a1, b1.trans h2⟩)
    · exact Or.inr (Or.inl ⟨a1, b2⟩)
    · exact Or.inl (a1.trans b2)
    · exact Or.inr (Or.inr ⟨a1, b1.trans h2⟩)
    · exact Or.inl (a1.trans b2)
    · exact Or.inr (Or.inr ⟨a1, b2⟩)

theorem not_connected_relWithout {R : RelCtx} {u v : WorldSym}
    (hR : IsPolytreeRel R) (h : ⟨u, v⟩ ∈ R ∨ ⟨v, u⟩ ∈ R) :
    ¬ Connected (relWithout R u v) u v := fun hc => by
  rcases h with huv | hvu
  · exact hR.2.2.1 ⟨u, v⟩ huv (hc.mono fun _ ha =>
      Finset.mem_erase.mpr ⟨(mem_relWithout.mp ha).2.1, (mem_relWithout.mp ha).1⟩)
  · exact hR.2.2.1 ⟨v, u⟩ hvu (hc.symm.mono fun _ ha =>
      Finset.mem_erase.mpr ⟨(mem_relWithout.mp ha).2.2, (mem_relWithout.mp ha).1⟩)

private theorem relWithout_eq_erase_of_edge {R : RelCtx} {u v : WorldSym}
    (hR : IsPolytreeRel R) (h : ⟨u, v⟩ ∈ R ∨ ⟨v, u⟩ ∈ R) :
    ∃ a : RelAtom, (a = ⟨u, v⟩ ∨ a = ⟨v, u⟩) ∧ a ∈ R ∧ relWithout R u v = R.erase a := by
  rcases h with huv | hvu
  · refine ⟨⟨u, v⟩, Or.inl rfl, huv, ?_⟩
    ext b; simp only [mem_relWithout, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩,
      fun ⟨h1, h2⟩ => ⟨h2, h1, fun heq => hR.2.1 ⟨u, v⟩ huv (heq ▸ h2)⟩⟩
  · refine ⟨⟨v, u⟩, Or.inr rfl, hvu, ?_⟩
    ext b; simp only [mem_relWithout, Finset.mem_erase]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h3, h1⟩,
      fun ⟨h1, h2⟩ => ⟨h2, fun heq => hR.2.1 ⟨v, u⟩ hvu (heq ▸ h2), h1⟩⟩

theorem connected_relWithout_cases {R : RelCtx} {u v x y : WorldSym}
    (hR : IsPolytreeRel R) (h : ⟨u, v⟩ ∈ R ∨ ⟨v, u⟩ ∈ R) (hxy : Connected R x y) :
    Connected (relWithout R u v) x y ∨
      (Connected (relWithout R u v) x u ∧ Connected (relWithout R u v) v y) ∨
      (Connected (relWithout R u v) x v ∧ Connected (relWithout R u v) u y) := by
  rcases relWithout_eq_erase_of_edge hR h with ⟨a, rfl | rfl, _, hEq⟩
  · simpa [hEq] using connected_erase_cases ⟨u, v⟩ hxy
  · have hc := connected_erase_cases ⟨v, u⟩ hxy; rw [← hEq] at hc; tauto

theorem connected_relComponent_of_connected_relWithout {R : RelCtx} {u v x y : WorldSym}
    (hxy : Connected (relWithout R u v) x y) (hx : Connected (relWithout R u v) x u) :
    Connected (relComponent R u v) x y := by
  revert hx; induction hxy with
  | rel _ _ hpq => intro hpu; exact Connected.rel (mem_relComponent.mpr ⟨hpq, hpu⟩)
  | refl z => intro _; exact Connected.refl _ z
  | symm _ _ hpq ih =>
    intro hqu; exact (ih (Connected.trans (Connected.mono (Finset.Subset.refl _) hpq) hqu)).symm
  | trans _ _ _ hpq _ ih1 ih2 =>
    intro hpu; exact (ih1 hpu).trans
      (ih2 (Connected.trans (Connected.symm (Connected.mono (Finset.Subset.refl _) hpq)) hpu))

theorem not_mem_relComponent_other {R : RelCtx} {u v w : WorldSym}
    (hR : IsPolytreeRel R) (h : ⟨u, v⟩ ∈ R ∨ ⟨v, u⟩ ∈ R)
    (hw : Connected (relWithout R u v) w v) :
    w ∉ worldSymsRel (relComponent R u v) ∧ w ≠ u := by
  have hnc := not_connected_relWithout hR h
  refine ⟨fun hm => ?_, fun heq => hnc (heq ▸ hw)⟩
  rcases mem_worldSymsRel.mp hm with ⟨a, ha, rfl | rfl⟩
  · exact hnc ((mem_relComponent.mp ha).2.symm.trans hw)
  · exact hnc (((Connected.rel (mem_relComponent.mp ha).1).symm.trans
      (mem_relComponent.mp ha).2).symm.trans hw)

theorem isPolytreeRel_relComponent {R : RelCtx} {u v : WorldSym} (hR : IsPolytreeRel R) :
    IsPolytreeRel (relComponent R u v) := by
  have hs := relComponent_subset_rel R u v
  refine ⟨fun a ha => hR.1 a (hs ha), fun a ha hr => hR.2.1 a (hs ha) (hs hr),
    fun a ha hc => hR.2.2.1 a (hs ha) (hc.mono (Finset.erase_subset_erase _ hs)),
    fun x hx y hy => ?_⟩
  have to_u : ∀ z ∈ worldSymsRel (relComponent R u v), Connected (relWithout R u v) z u :=
    fun z hz => by
      rcases mem_worldSymsRel.mp hz with ⟨a, ha, rfl | rfl⟩
      · exact (mem_relComponent.mp ha).2
      · exact (Connected.rel (mem_relComponent.mp ha).1).symm.trans (mem_relComponent.mp ha).2
  exact connected_relComponent_of_connected_relWithout ((to_u x hx).trans (to_u y hy).symm)
    (to_u x hx)

private theorem connected_relComponent_lift {R S : RelCtx} {u₀ v₀ z₁ z₂ : WorldSym}
    (hS : S ⊆ relWithout R u₀ v₀) (hconn : Connected S z₁ z₂)
    (hz₂ : Connected (relWithout R u₀ v₀) z₂ u₀) :
    Connected (S ∩ relComponent R u₀ v₀) z₁ z₂ := by
  revert hz₂; induction hconn with
  | rel _ _ hpq =>
    intro hz₂; have hpq' := hS hpq
    exact Connected.rel (Finset.mem_inter.mpr ⟨hpq, mem_relComponent.mpr
      ⟨hpq', (Connected.rel hpq').trans hz₂⟩⟩)
  | refl z => intro _; exact Connected.refl _ z
  | symm _ _ h ih =>
    intro hzu; exact (ih (Connected.trans (Connected.symm (Connected.mono hS h)) hzu)).symm
  | trans _ _ _ _ h2 ih1 ih2 =>
    intro hzu; exact (ih1 (Connected.trans (Connected.mono hS h2) hzu)).trans (ih2 hzu)

private theorem mem_relComponent_nested_of_relWithout {R : RelCtx} {u a b c : WorldSym}
    {e : RelAtom} (heW : e ∈ relWithout (relWithout R u a) b c)
    (heC : Connected (relWithout (relWithout R u a) b c) e.src b)
    (hbu : Connected (relWithout R u a) b u) :
    e ∈ relComponent (relComponent R u a) b c := by
  have he_cux : e ∈ relComponent R u a := mem_relComponent.mpr
    ⟨(mem_relWithout.mp heW).1, (heC.mono (relWithout_subset _ _ _)).trans hbu⟩
  have hstep := connected_relComponent_lift (relWithout_subset (relWithout R u a) b c) heC hbu
  have hinter : relWithout (relWithout R u a) b c ∩ relComponent R u a ⊆
      relWithout (relComponent R u a) b c := fun d hd => by
    rcases Finset.mem_inter.mp hd with ⟨hd1, hd2⟩
    exact mem_relWithout.mpr ⟨hd2, (mem_relWithout.mp hd1).2.1, (mem_relWithout.mp hd1).2.2⟩
  exact mem_relComponent.mpr ⟨mem_relWithout.mpr
    ⟨he_cux, (mem_relWithout.mp heW).2.1, (mem_relWithout.mp heW).2.2⟩, hstep.mono hinter⟩

theorem relComponent_nested_distal {R : RelCtx} {u x y : WorldSym} (hR : IsPolytreeRel R)
    (hx : ⟨u, x⟩ ∈ R ∨ ⟨x, u⟩ ∈ R)
    (hy : ⟨u, y⟩ ∈ relComponent R u x ∨ ⟨y, u⟩ ∈ relComponent R u x) :
    relComponent (relComponent R u x) y u = relComponent R y u := by
  have hyR : ⟨u, y⟩ ∈ R ∨ ⟨y, u⟩ ∈ R :=
    hy.elim (fun h => Or.inl (relComponent_subset_rel R u x h))
      (fun h => Or.inr (relComponent_subset_rel R u x h))
  have hyu : Connected (relWithout R u x) y u := hy.elim
    (fun h => (Connected.rel (relComponent_subset R u x h)).symm) fun h => (mem_relComponent.mp h).2
  have hyx : y ≠ x := fun h => not_connected_relWithout hR hx (h ▸ hyu).symm
  have hyu_ne : y ≠ u := fun h => hyR.elim (fun hm => hR.1 _ hm (by simp [h]))
    fun hm => hR.1 _ hm (by simp [h])
  have hux_ne : u ≠ x := fun h => hx.elim (fun hm => hR.1 _ hm (by simp [h]))
    fun hm => hR.1 _ hm (by simp [h])
  rcases relWithout_eq_erase_of_edge hR hx with ⟨e₁, he₁_eq, he₁_R, hRux⟩
  have he₁_in : e₁ ∈ relWithout R y u := mem_relWithout.mpr ⟨he₁_R,
    fun h => by rcases he₁_eq with rfl | rfl <;> simp_all,
    fun h => by rcases he₁_eq with rfl | rfl <;> simp_all⟩
  have he₁_erase : (relWithout R y u).erase e₁ = relWithout (relWithout R u x) y u := by
    ext a; simp only [Finset.mem_erase, mem_relWithout, hRux]; tauto
  have hsub_conn : ∀ z, Connected (relWithout R y u) z y →
      Connected (relWithout (relWithout R u x) y u) z y := fun z hzy => by
    rcases connected_erase_cases e₁ hzy with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
    · rwa [← he₁_erase]
    · rw [he₁_erase] at h2
      rcases he₁_eq with rfl | rfl
      · exact absurd ((h2.mono (relWithout_subset _ _ _)).trans hyu).symm
          (not_connected_relWithout hR hx)
      · exact absurd (h2.mono (relWithout_mono (relWithout_subset R u x) y u)).symm
          (not_connected_relWithout hR (Or.symm hyR))
    · rw [he₁_erase] at h2
      rcases he₁_eq with rfl | rfl
      · exact absurd (h2.mono (relWithout_mono (relWithout_subset R u x) y u)).symm
          (not_connected_relWithout hR (Or.symm hyR))
      · exact absurd ((h2.mono (relWithout_subset _ _ _)).trans hyu).symm
          (not_connected_relWithout hR hx)
  ext a; constructor <;> intro ha
  · rcases mem_relComponent.mp ha with ⟨haW, haC⟩
    rcases mem_relWithout.mp haW with ⟨haCux, h1, h2⟩
    exact mem_relComponent.mpr ⟨mem_relWithout.mpr ⟨relComponent_subset_rel R u x haCux, h1, h2⟩,
      haC.mono (relWithout_mono (relComponent_subset_rel R u x) y u)⟩
  · rcases mem_relComponent.mp ha with ⟨haW, haC⟩
    have ha_ne : a ≠ e₁ := fun heq => by
      have he₁_u : Connected (relWithout R y u) e₁.src u := by
        rcases he₁_eq with rfl | rfl
        · exact Connected.refl _ _
        · exact Connected.rel he₁_in
      exact not_connected_relWithout hR (Or.symm hyR) (he₁_u.symm.trans (heq ▸ haC)).symm
    exact mem_relComponent_nested_of_relWithout
      (he₁_erase ▸ Finset.mem_erase.mpr ⟨ha_ne, haW⟩) (hsub_conn a.src haC) hyu

theorem relComponent_comm_self {R : RelCtx} {u x y : WorldSym} :
    relComponent (relComponent R u x) u y = relComponent (relComponent R u y) u x := by
  have half : ∀ (x y : WorldSym) {a : RelAtom}, a ∈ relComponent (relComponent R u x) u y →
      a ∈ relWithout (relWithout R u x) u y ∧
      Connected (relWithout (relWithout R u x) u y) a.src u := fun x y a ha =>
    let ⟨haW, haC⟩ := mem_relComponent.mp ha
    ⟨relWithout_mono (relComponent_subset R u x) u y haW,
      haC.mono (relWithout_mono (relComponent_subset R u x) u y)⟩
  have hEq : relWithout (relWithout R u x) u y = relWithout (relWithout R u y) u x := by
    ext b; simp only [mem_relWithout]; tauto
  ext a; constructor <;> intro ha
  · obtain ⟨h1, h2⟩ := half x y ha
    exact mem_relComponent_nested_of_relWithout (hEq ▸ h1) (hEq ▸ h2) (Connected.refl _ u)
  · obtain ⟨h1, h2⟩ := half y x ha
    exact mem_relComponent_nested_of_relWithout (hEq.symm ▸ h1) (hEq.symm ▸ h2) (Connected.refl _ u)

theorem exists_unique_step_of_connected {R : RelCtx} (hR : IsPolytreeRel R) {u w : WorldSym}
    (huw : Connected R u w) (hne : u ≠ w) :
    ∃ v : WorldSym,
      ((⟨u, v⟩ ∈ R ∨ ⟨v, u⟩ ∈ R) ∧ Connected (relComponent R v u) v w) ∧
      ∀ v' : WorldSym, ((⟨u, v'⟩ ∈ R ∨ ⟨v', u⟩ ∈ R) ∧ Connected (relComponent R v' u) v' w) →
        v' = v := by
  have hex : ∀ (n : ℕ) (S : RelCtx), S.card ≤ n → IsPolytreeRel S → ∀ {a b : WorldSym},
      Connected S a b → a ≠ b →
      ∃ v, (⟨a, v⟩ ∈ S ∨ ⟨v, a⟩ ∈ S) ∧ Connected (relComponent S v a) v b := fun n => by
    induction n with
    | zero =>
      intro S hc _ a b hab hne'
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
      subst hS; exact absurd ((connected_not_mem_iff (by simp)).mp hab) hne'
    | succ n ih =>
      intro S hc hS a b hab hne'
      have hstep : ∃ x, (⟨a, x⟩ ∈ S ∨ ⟨x, a⟩ ∈ S) ∧ Connected S x b :=
        (Connected.path_induction
          (motive := fun z => z ≠ b → ∃ x, (⟨z, x⟩ ∈ S ∨ ⟨x, z⟩ ∈ S) ∧ Connected S x b)
          (fun h => absurd rfl h) (fun r c _ _ => ⟨_, Or.inl r, c⟩)
          (fun r c _ _ => ⟨_, Or.inr r, c⟩) hab) hne'
      rcases hstep with ⟨x, hax, hxb⟩
      rcases connected_relWithout_cases hS hax hxb with h1 | ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [relWithout_comm] at h1
        exact ⟨x, hax, connected_relComponent_of_connected_relWithout h1 (Connected.refl _ x)⟩
      · exact absurd h1.symm (not_connected_relWithout hS hax)
      · have hsub := connected_relComponent_of_connected_relWithout h2 (Connected.refl _ a)
        have hc' := Nat.le_of_lt_succ ((card_relComponent_lt (Or.symm hax)).trans_le hc)
        rcases ih (relComponent S a x) hc' (isPolytreeRel_relComponent hS) hsub hne' with
          ⟨v, hav, hvb⟩
        rw [relComponent_nested_distal hS hax hav] at hvb
        exact ⟨v, hav.elim (fun h => Or.inl (relComponent_subset_rel S a x h))
          (fun h => Or.inr (relComponent_subset_rel S a x h)), hvb⟩
  rcases hex R.card R le_rfl hR huw hne with ⟨v, huv, hvw⟩
  refine ⟨v, ⟨huv, hvw⟩, fun v' ⟨huv', hv'w⟩ => by_contra fun hne_v => ?_⟩
  have huv_ne : u ≠ v := huv.elim (hR.1 _) fun h => (hR.1 _ h).symm
  rcases relWithout_eq_erase_of_edge hR huv with ⟨e, he_eq, _, hRuv⟩
  have hsub_uv : (relWithout R v' u).erase e ⊆ relWithout R u v :=
    hRuv ▸ Finset.erase_subset_erase _ (relWithout_subset R v' u)
  have h1 : Connected (relWithout R u v) v w :=
    relWithout_comm R u v ▸ hvw.mono (relComponent_subset R v u)
  have h2' : Connected (relWithout R v' u) v' w := hv'w.mono (relComponent_subset R v' u)
  have h2_erase : Connected ((relWithout R v' u).erase e) v' w := by
    rcases connected_erase_cases e h2' with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact h
    · exfalso; rcases he_eq with rfl | rfl
      · rw [relWithout_comm] at ha
        exact not_connected_relWithout hR huv' (ha.mono (Finset.erase_subset _ _)).symm
      · exact not_connected_relWithout hR huv (h1.trans (hb.mono hsub_uv).symm).symm
    · exfalso; rcases he_eq with rfl | rfl
      · exact not_connected_relWithout hR huv (h1.trans (hb.mono hsub_uv).symm).symm
      · rw [relWithout_comm] at ha
        exact not_connected_relWithout hR huv' (ha.mono (Finset.erase_subset _ _)).symm
  have huv'_conn : Connected (relWithout R u v) u v' := huv'.elim
    (fun h => Connected.rel (mem_relWithout.mpr ⟨h, fun he => hne_v (congrArg RelAtom.dst he),
      fun he => huv_ne (congrArg RelAtom.src he)⟩))
    fun h => (Connected.rel (mem_relWithout.mpr ⟨h, fun he => huv_ne (congrArg RelAtom.dst he),
      fun he => hne_v (congrArg RelAtom.src he)⟩)).symm
  exact not_connected_relWithout hR huv ((huv'_conn.trans (h2_erase.mono hsub_uv)).trans h1.symm)

/-! ### Left, Right, Classical, and Intuitionistic Formula Interpretations -/

/-- Sorted list of formulas labelled at world `u` in cedent `Γ`. -/
noncomputable def localFormulas (u : WorldSym) (Γ : Cedent) : List Formula :=
  ((Γ.filter fun lf => lf.world = u).map LabFormula.formula).sort (· ≤ ·)

/-- Sorted list of forward neighbor worlds `v` with `⟨u, v⟩ ∈ R`. -/
noncomputable def fwdNeighbors (u : WorldSym) (R : RelCtx) : List WorldSym :=
  ((R.filter fun a => a.src = u).image RelAtom.dst).sort (· ≤ ·)

/-- Sorted list of backward neighbor worlds `v` with `⟨v, u⟩ ∈ R`. -/
noncomputable def bwdNeighbors (u : WorldSym) (R : RelCtx) : List WorldSym :=
  ((R.filter fun a => a.dst = u).image RelAtom.src).sort (· ≤ ·)

private theorem localFormulas_eq (u : WorldSym) (Γ : Cedent) :
    ((localFormulas u Γ : List Formula) : Multiset Formula) =
      (Γ.filter fun lf => lf.world = u).map LabFormula.formula := by
  unfold localFormulas; exact Multiset.sort_eq _ _

theorem mem_localFormulas {u : WorldSym} {Γ : Cedent} {A : Formula} :
    A ∈ localFormulas u Γ ↔ ⟨u, A⟩ ∈ Γ := by
  rw [← Multiset.mem_coe, localFormulas_eq, Multiset.mem_map]
  constructor
  · rintro ⟨⟨w, B⟩, hmem, rfl⟩
    have hf := Multiset.mem_filter.mp hmem
    have hw : w = u := hf.2
    subst hw; exact hf.1
  · intro hmem
    exact ⟨⟨u, A⟩, Multiset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩

theorem mem_fwdNeighbors {u v : WorldSym} {R : RelCtx} :
    v ∈ fwdNeighbors u R ↔ ⟨u, v⟩ ∈ R := by
  unfold fwdNeighbors
  rw [Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, d⟩, hmem, rfl⟩
    have hf := Finset.mem_filter.mp hmem
    have hs : s = u := hf.2
    subst hs; exact hf.1
  · intro hmem
    exact ⟨⟨u, v⟩, Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩

theorem mem_bwdNeighbors {u v : WorldSym} {R : RelCtx} :
    v ∈ bwdNeighbors u R ↔ ⟨v, u⟩ ∈ R := by
  unfold bwdNeighbors
  rw [Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, d⟩, hmem, rfl⟩
    have hf := Finset.mem_filter.mp hmem
    have hd : d = u := hf.2
    subst hd; exact hf.1
  · intro hmem
    exact ⟨⟨v, u⟩, Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩

theorem fwdNeighbors_nodup (u : WorldSym) (R : RelCtx) : (fwdNeighbors u R).Nodup :=
  Finset.sort_nodup _ _

theorem bwdNeighbors_nodup (u : WorldSym) (R : RelCtx) : (bwdNeighbors u R).Nodup :=
  Finset.sort_nodup _ _

theorem localFormulas_cons_ne {u v : WorldSym} (hvu : v ≠ u) (A : Formula) (Γ : Cedent) :
    localFormulas u (⟨v, A⟩ ::ₘ Γ) = localFormulas u Γ := by
  unfold localFormulas
  rw [Multiset.filter_cons_of_neg (a := ⟨v, A⟩) Γ hvu]

theorem localFormulas_cons_here (u : WorldSym) (A : Formula) (Γ : Cedent) :
    List.Perm (localFormulas u (⟨u, A⟩ ::ₘ Γ)) (A :: localFormulas u Γ) := by
  rw [← Multiset.coe_eq_coe, localFormulas_eq]
  change _ = A ::ₘ ((localFormulas u Γ : List Formula) : Multiset Formula)
  rw [localFormulas_eq,
    Multiset.filter_cons_of_pos (p := fun lf : LabFormula => lf.world = u) Γ rfl,
    Multiset.map_cons]

private theorem list_map_attach {α β : Type*} (L : List α) (f : α → β) :
    L.attach.map (fun x => f x.1) = L.map f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg (f a :: ·) ih

/-- Left formula interpretation `lfm u (R ⊢ Γ)` (`def:left-interpretation`). -/
noncomputable def lfm (u : WorldSym) (R : RelCtx) (Γ : Cedent) : Formula :=
  let locals := bigAnd (localFormulas u Γ)
  let fwds := bigAnd ((fwdNeighbors u R).attach.map fun v =>
    (lfm v.1 (relComponent R v.1 u) Γ).dia)
  let bwds := bigAnd ((bwdNeighbors u R).attach.map fun v =>
    (lfm v.1 (relComponent R v.1 u) Γ).bdia)
  locals.and (fwds.and bwds)
termination_by R.card
decreasing_by
  · exact card_relComponent_lt (Or.inl (mem_fwdNeighbors.mp v.2))
  · exact card_relComponent_lt (Or.inr (mem_bwdNeighbors.mp v.2))

/-- Right formula interpretation `rfm u (R ⊢ Δ)` (`def:rigth-interpretation`). -/
noncomputable def rfm (u : WorldSym) (R : RelCtx) (Δ : Cedent) : Formula :=
  let locals := bigOr (localFormulas u Δ)
  let fwds := bigOr ((fwdNeighbors u R).attach.map fun v =>
    (rfm v.1 (relComponent R v.1 u) Δ).box)
  let bwds := bigOr ((bwdNeighbors u R).attach.map fun v =>
    (rfm v.1 (relComponent R v.1 u) Δ).bbox)
  locals.or (fwds.or bwds)
termination_by R.card
decreasing_by
  · exact card_relComponent_lt (Or.inl (mem_fwdNeighbors.mp v.2))
  · exact card_relComponent_lt (Or.inr (mem_bwdNeighbors.mp v.2))

/-- Classical formula interpretation `cfm u (R ⊢ Γ ⇒ Δ)` (`def:classical-interpretation`). -/
noncomputable def cfm (u : WorldSym) (R : RelCtx) (Γ Δ : Cedent) : Formula :=
  (lfm u R Γ).imp (rfm u R Δ)

/-- Intuitionistic formula interpretation `ifm u (R ⊢ Γ ⇒ w : A)`
(`def:intuitionistic-interpretation`). -/
noncomputable def ifm (u : WorldSym) (R : RelCtx) (Γ : Cedent) (w : WorldSym) (A : Formula) :
    Formula :=
  let _ := Classical.propDecidable
  if u = w then
    (lfm u R Γ).imp A
  else
    match (fwdNeighbors u R).attach.find?
        (fun v => decide (Connected (relComponent R v.1 u) v.1 w)) with
    | some ⟨v, _⟩ => (lfm u (relComponent R u v) Γ).imp (ifm v (relComponent R v u) Γ w A).box
    | none =>
      match (bwdNeighbors u R).attach.find?
          (fun v => decide (Connected (relComponent R v.1 u) v.1 w)) with
      | some ⟨v, _⟩ => (lfm u (relComponent R u v) Γ).imp (ifm v (relComponent R v u) Γ w A).bbox
      | none => (lfm u R Γ).imp A
termination_by R.card
decreasing_by
  · exact card_relComponent_lt (Or.inl (mem_fwdNeighbors.mp ‹_›))
  · exact card_relComponent_lt (Or.inr (mem_bwdNeighbors.mp ‹_›))

theorem lfm_eq (u : WorldSym) (R : RelCtx) (Γ : Cedent) :
    lfm u R Γ = (bigAnd (localFormulas u Γ)).and
      ((bigAnd ((fwdNeighbors u R).map fun v => (lfm v (relComponent R v u) Γ).dia)).and
       (bigAnd ((bwdNeighbors u R).map fun v => (lfm v (relComponent R v u) Γ).bdia))) := by
  rw [lfm, list_map_attach (fwdNeighbors u R) (fun v => (lfm v (relComponent R v u) Γ).dia),
    list_map_attach (bwdNeighbors u R) (fun v => (lfm v (relComponent R v u) Γ).bdia)]

theorem rfm_eq (u : WorldSym) (R : RelCtx) (Δ : Cedent) :
    rfm u R Δ = (bigOr (localFormulas u Δ)).or
      ((bigOr ((fwdNeighbors u R).map fun v => (rfm v (relComponent R v u) Δ).box)).or
       (bigOr ((bwdNeighbors u R).map fun v => (rfm v (relComponent R v u) Δ).bbox))) := by
  rw [rfm, list_map_attach (fwdNeighbors u R) (fun v => (rfm v (relComponent R v u) Δ).box),
    list_map_attach (bwdNeighbors u R) (fun v => (rfm v (relComponent R v u) Δ).bbox)]

theorem cfm_eq (u : WorldSym) (R : RelCtx) (Γ Δ : Cedent) :
    cfm u R Γ Δ = (lfm u R Γ).imp (rfm u R Δ) := by
  unfold cfm; rfl

theorem ifm_self (u : WorldSym) (R : RelCtx) (Γ : Cedent) (A : Formula) :
    ifm u R Γ u A = (lfm u R Γ).imp A := by
  rw [ifm]; simp only [↓reduceIte]

theorem ifm_fwd {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A : Formula}
    (hR : IsPolytreeRel R) (hne : u ≠ w) (huv : ⟨u, v⟩ ∈ R)
    (hvw : Connected (relComponent R v u) v w) :
    ifm u R Γ w A = (lfm u (relComponent R u v) Γ).imp (ifm v (relComponent R v u) Γ w A).box := by
  classical
  rw [ifm]; simp only [hne, ↓reduceIte]
  rcases exists_unique_step_of_connected hR
    ((Connected.rel huv).trans (hvw.mono (relComponent_subset_rel R v u))) hne with ⟨v₀, _, huniq⟩
  have hv₀ : v = v₀ := huniq v ⟨Or.inl huv, hvw⟩
  subst hv₀
  cases hfind : (fwdNeighbors u R).attach.find?
      (fun x => @decide (Connected (relComponent R x.1 u) x.1 w) (Classical.propDecidable _)) with
  | none =>
    exact absurd (List.find?_eq_none.mp hfind ⟨v, mem_fwdNeighbors.mpr huv⟩ (List.mem_attach _ _))
      (by simp [hvw])
  | some p =>
    rcases p with ⟨v', hv'⟩
    have hp := List.find?_some hfind
    have hv'w : Connected (relComponent R v' u) v' w :=
      @of_decide_eq_true _ (Classical.propDecidable _) (by simpa using hp)
    have heq := huniq v' ⟨Or.inl (mem_fwdNeighbors.mp hv'), hv'w⟩
    subst heq; rfl

theorem ifm_bwd {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A : Formula}
    (hR : IsPolytreeRel R) (hne : u ≠ w) (hvu : ⟨v, u⟩ ∈ R)
    (hvw : Connected (relComponent R v u) v w) :
    ifm u R Γ w A =
      (lfm u (relComponent R u v) Γ).imp (ifm v (relComponent R v u) Γ w A).bbox := by
  classical
  rw [ifm]; simp only [hne, ↓reduceIte]
  have huw : Connected R u w :=
    (Connected.rel hvu).symm.trans (hvw.mono (relComponent_subset_rel R v u))
  rcases exists_unique_step_of_connected hR huw hne with ⟨v₀, _, huniq⟩
  have hv₀ : v = v₀ := huniq v ⟨Or.inr hvu, hvw⟩
  subst hv₀
  have hfwd_none : (fwdNeighbors u R).attach.find?
      (fun x => @decide (Connected (relComponent R x.1 u) x.1 w) (Classical.propDecidable _)) =
      none := by
    refine List.find?_eq_none.mpr fun ⟨v', hv'⟩ _ hp => ?_
    have hv'w : Connected (relComponent R v' u) v' w :=
      @of_decide_eq_true _ (Classical.propDecidable _) hp
    have hv_eq : v' = v := huniq v' ⟨Or.inl (mem_fwdNeighbors.mp hv'), hv'w⟩
    subst hv_eq
    exact hR.2.1 ⟨v', u⟩ hvu (mem_fwdNeighbors.mp hv')
  rw [hfwd_none]
  cases hfind : (bwdNeighbors u R).attach.find?
      (fun x => @decide (Connected (relComponent R x.1 u) x.1 w) (Classical.propDecidable _)) with
  | none =>
    exact absurd (List.find?_eq_none.mp hfind ⟨v, mem_bwdNeighbors.mpr hvu⟩ (List.mem_attach _ _))
      (by simp [hvw])
  | some p =>
    rcases p with ⟨v', hv'⟩
    have hp := List.find?_some hfind
    have hv'w : Connected (relComponent R v' u) v' w :=
      @of_decide_eq_true _ (Classical.propDecidable _) (by simpa using hp)
    have hv_eq : v' = v := huniq v' ⟨Or.inr (mem_bwdNeighbors.mp hv'), hv'w⟩
    subst hv_eq; rfl

theorem isClosed_lfm (u : WorldSym) (R : RelCtx) {Γ : Cedent} (hΓ : IsClosedCedent Γ) :
    (lfm u R Γ).IsClosed := by
  have aux : ∀ n S u, S.card = n → (lfm u S Γ).IsClosed := fun n =>
    Nat.strongRecOn n fun n ih S u hcard => by
      rw [lfm_eq]
      refine Formula.isClosed_and (isClosed_bigAnd fun _ h => hΓ _ (mem_localFormulas.mp h))
        (Formula.isClosed_and (isClosed_bigAnd fun _ h => ?_) (isClosed_bigAnd fun _ h => ?_))
      · rcases List.mem_map.mp h with ⟨v, hv, rfl⟩
        exact Formula.isClosed_dia (ih _ (hcard ▸ card_relComponent_lt
          (Or.inl (mem_fwdNeighbors.mp hv))) _ v rfl)
      · rcases List.mem_map.mp h with ⟨v, hv, rfl⟩
        exact Formula.isClosed_bdia (ih _ (hcard ▸ card_relComponent_lt
          (Or.inr (mem_bwdNeighbors.mp hv))) _ v rfl)
  exact aux R.card R u rfl

theorem isClosed_rfm (u : WorldSym) (R : RelCtx) {Δ : Cedent} (hΔ : IsClosedCedent Δ) :
    (rfm u R Δ).IsClosed := by
  have aux : ∀ n S u, S.card = n → (rfm u S Δ).IsClosed := fun n =>
    Nat.strongRecOn n fun n ih S u hcard => by
      rw [rfm_eq]
      refine Formula.isClosed_or (isClosed_bigOr fun _ h => hΔ _ (mem_localFormulas.mp h))
        (Formula.isClosed_or (isClosed_bigOr fun _ h => ?_) (isClosed_bigOr fun _ h => ?_))
      · rcases List.mem_map.mp h with ⟨v, hv, rfl⟩
        exact Formula.isClosed_box (ih _ (hcard ▸ card_relComponent_lt
          (Or.inl (mem_fwdNeighbors.mp hv))) _ v rfl)
      · rcases List.mem_map.mp h with ⟨v, hv, rfl⟩
        exact Formula.isClosed_bbox (ih _ (hcard ▸ card_relComponent_lt
          (Or.inr (mem_bwdNeighbors.mp hv))) _ v rfl)
  exact aux R.card R u rfl

theorem isClosed_cfm (u : WorldSym) (R : RelCtx) {Γ Δ : Cedent}
    (hΓ : IsClosedCedent Γ) (hΔ : IsClosedCedent Δ) : (cfm u R Γ Δ).IsClosed :=
  Formula.isClosed_imp (isClosed_lfm u R hΓ) (isClosed_rfm u R hΔ)

theorem isClosed_ifm {u w : WorldSym} {R : RelCtx} {Γ : Cedent} {A : Formula}
    (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) : (ifm u R Γ w A).IsClosed := by
  have aux : ∀ n S u, S.card = n → (ifm u S Γ w A).IsClosed := fun n =>
    Nat.strongRecOn n fun n ih S u hcard => by
      rw [ifm]
      split_ifs
      · exact Formula.isClosed_imp (isClosed_lfm _ _ hΓ) hA
      · split
        next v hv _ =>
          exact Formula.isClosed_imp (isClosed_lfm _ _ hΓ) (Formula.isClosed_box
            (ih _ (hcard ▸ card_relComponent_lt (Or.inl (mem_fwdNeighbors.mp hv))) _ v rfl))
        next =>
          split
          next v hv _ =>
            exact Formula.isClosed_imp (isClosed_lfm _ _ hΓ) (Formula.isClosed_bbox
              (ih _ (hcard ▸ card_relComponent_lt (Or.inr (mem_bwdNeighbors.mp hv))) _ v rfl))
          next => exact Formula.isClosed_imp (isClosed_lfm _ _ hΓ) hA
  exact aux R.card R u rfl

theorem propSyms_lfm_subset (u : WorldSym) (R : RelCtx) (Γ : Cedent) :
    (lfm u R Γ).propSyms ⊆ propSymsCedent Γ := by
  have aux : ∀ n S u, S.card = n → (lfm u S Γ).propSyms ⊆ propSymsCedent Γ := fun n =>
    Nat.strongRecOn n fun n ih S u hcard P hP => by
      rw [lfm_eq] at hP
      simp only [Formula.propSyms_and, Finset.mem_union, propSyms_bigAnd, List.mem_map] at hP
      rcases hP with ⟨A, hA, hPA⟩ | ⟨_, ⟨v, hv, rfl⟩, hPA⟩ | ⟨_, ⟨v, hv, rfl⟩, hPA⟩
      · exact mem_propSymsCedent.mpr ⟨⟨u, A⟩, mem_localFormulas.mp hA, hPA⟩
      · rw [Formula.propSyms_dia] at hPA
        exact ih _ (hcard ▸ card_relComponent_lt (Or.inl (mem_fwdNeighbors.mp hv))) _ v rfl hPA
      · rw [Formula.propSyms_bdia] at hPA
        exact ih _ (hcard ▸ card_relComponent_lt (Or.inr (mem_bwdNeighbors.mp hv))) _ v rfl hPA
  exact aux R.card R u rfl

theorem propSyms_rfm_subset (u : WorldSym) (R : RelCtx) (Δ : Cedent) :
    (rfm u R Δ).propSyms ⊆ propSymsCedent Δ := by
  have aux : ∀ n S u, S.card = n → (rfm u S Δ).propSyms ⊆ propSymsCedent Δ := fun n =>
    Nat.strongRecOn n fun n ih S u hcard P hP => by
      rw [rfm_eq] at hP
      simp only [Formula.propSyms_or, Finset.mem_union, propSyms_bigOr, List.mem_map] at hP
      rcases hP with ⟨A, hA, hPA⟩ | ⟨_, ⟨v, hv, rfl⟩, hPA⟩ | ⟨_, ⟨v, hv, rfl⟩, hPA⟩
      · exact mem_propSymsCedent.mpr ⟨⟨u, A⟩, mem_localFormulas.mp hA, hPA⟩
      · rw [Formula.propSyms_box] at hPA
        exact ih _ (hcard ▸ card_relComponent_lt (Or.inl (mem_fwdNeighbors.mp hv))) _ v rfl hPA
      · rw [Formula.propSyms_bbox] at hPA
        exact ih _ (hcard ▸ card_relComponent_lt (Or.inr (mem_bwdNeighbors.mp hv))) _ v rfl hPA
  exact aux R.card R u rfl

theorem propSyms_ifm_subset (u w : WorldSym) (R : RelCtx) (Γ : Cedent) (A : Formula) :
    (ifm u R Γ w A).propSyms ⊆ propSymsCedent Γ ∪ A.propSyms := by
  have aux : ∀ n S u, S.card = n →
      (ifm u S Γ w A).propSyms ⊆ propSymsCedent Γ ∪ A.propSyms := fun n =>
    Nat.strongRecOn n fun n ih S u hcard P hP => by
      rw [ifm] at hP
      split_ifs at hP
      · simp only [Formula.propSyms_imp, Finset.mem_union] at hP ⊢
        exact hP.elim (fun h => Or.inl (propSyms_lfm_subset _ _ _ h)) Or.inr
      · split at hP
        next v hv _ =>
          simp only [Formula.propSyms_imp, Formula.propSyms_box, Finset.mem_union] at hP ⊢
          exact hP.elim (fun h => Or.inl (propSyms_lfm_subset _ _ _ h))
            (fun h => Finset.mem_union.mp (ih _ (hcard ▸ card_relComponent_lt
              (Or.inl (mem_fwdNeighbors.mp hv))) _ v rfl h))
        next =>
          split at hP
          next v hv _ =>
            simp only [Formula.propSyms_imp, Formula.propSyms_bbox, Finset.mem_union] at hP ⊢
            exact hP.elim (fun h => Or.inl (propSyms_lfm_subset _ _ _ h))
              (fun h => Finset.mem_union.mp (ih _ (hcard ▸ card_relComponent_lt
                (Or.inr (mem_bwdNeighbors.mp hv))) _ v rfl h))
          next =>
            simp only [Formula.propSyms_imp, Finset.mem_union] at hP ⊢
            exact hP.elim (fun h => Or.inl (propSyms_lfm_subset _ _ _ h)) Or.inr
  exact aux R.card R u rfl

theorem lfm_cons_not_mem {u v : WorldSym} {R : RelCtx} {Γ : Cedent} {A : Formula}
    (hvu : v ≠ u) (hvR : v ∉ worldSymsRel R) :
    lfm u R (⟨v, A⟩ ::ₘ Γ) = lfm u R Γ := by
  have aux : ∀ n S u, S.card = n → v ≠ u → v ∉ worldSymsRel S →
      lfm u S (⟨v, A⟩ ::ₘ Γ) = lfm u S Γ := fun n =>
    Nat.strongRecOn n fun n ih S u hcard hne hvS => by
      rw [lfm_eq, lfm_eq, localFormulas_cons_ne hne]
      congr 1; congr 1
      · congr 1; refine List.map_congr_left fun x hx => ?_
        have hux : ⟨u, x⟩ ∈ S := mem_fwdNeighbors.mp hx
        have hvx : v ≠ x := fun h => hvS (h ▸ dst_mem_worldSymsRel hux)
        have hsub : v ∉ worldSymsRel (relComponent S x u) :=
          fun hm => hvS (worldSymsRel_mono (relComponent_subset_rel S x u) hm)
        rw [ih _ (hcard ▸ card_relComponent_lt (Or.inl hux)) _ x rfl hvx hsub]
      · congr 1; refine List.map_congr_left fun x hx => ?_
        have hxu : ⟨x, u⟩ ∈ S := mem_bwdNeighbors.mp hx
        have hvx : v ≠ x := fun h => hvS (h ▸ src_mem_worldSymsRel hxu)
        have hsub : v ∉ worldSymsRel (relComponent S x u) :=
          fun hm => hvS (worldSymsRel_mono (relComponent_subset_rel S x u) hm)
        rw [ih _ (hcard ▸ card_relComponent_lt (Or.inr hxu)) _ x rfl hvx hsub]
  exact aux R.card R u rfl hvu hvR

theorem ifm_cons_not_mem {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A C : Formula}
    (hvu : v ≠ u) (hvR : v ∉ worldSymsRel R) :
    ifm u R (⟨v, A⟩ ::ₘ Γ) w C = ifm u R Γ w C := by
  have aux : ∀ n S u, S.card = n → v ≠ u → v ∉ worldSymsRel S →
      ifm u S (⟨v, A⟩ ::ₘ Γ) w C = ifm u S Γ w C := fun n =>
    Nat.strongRecOn n fun n ih S u hcard hne hvS => by
      rw [ifm, ifm]; split_ifs
      · rw [lfm_cons_not_mem hne hvS]
      · split
        next x hx _ =>
          have hux : ⟨u, x⟩ ∈ S := mem_fwdNeighbors.mp hx
          have hvx : v ≠ x := fun h => hvS (h ▸ dst_mem_worldSymsRel hux)
          have hsub1 : v ∉ worldSymsRel (relComponent S u x) :=
            fun hm => hvS (worldSymsRel_mono (relComponent_subset_rel S u x) hm)
          have hsub2 : v ∉ worldSymsRel (relComponent S x u) :=
            fun hm => hvS (worldSymsRel_mono (relComponent_subset_rel S x u) hm)
          rw [lfm_cons_not_mem hne hsub1,
            ih _ (hcard ▸ card_relComponent_lt (Or.inl hux)) _ x rfl hvx hsub2]
        next =>
          split
          next x hx _ =>
            have hxu : ⟨x, u⟩ ∈ S := mem_bwdNeighbors.mp hx
            have hvx : v ≠ x := fun h => hvS (h ▸ src_mem_worldSymsRel hxu)
            have hsub1 : v ∉ worldSymsRel (relComponent S u x) :=
              fun hm => hvS (worldSymsRel_mono (relComponent_subset_rel S u x) hm)
            have hsub2 : v ∉ worldSymsRel (relComponent S x u) :=
              fun hm => hvS (worldSymsRel_mono (relComponent_subset_rel S x u) hm)
            rw [lfm_cons_not_mem hne hsub1,
              ih _ (hcard ▸ card_relComponent_lt (Or.inr hxu)) _ x rfl hvx hsub2]
          next => rw [lfm_cons_not_mem hne hvS]
  exact aux R.card R u rfl hvu hvR

theorem lfm_cons_here {u : WorldSym} {R : RelCtx} {Γ : Cedent} {B : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hB : B.IsClosed) :
    IKt2Provable ((lfm u R (⟨u, B⟩ ::ₘ Γ)).iff ((lfm u R Γ).and B)) := by
  have hΓB : IsClosedCedent (⟨u, B⟩ ::ₘ Γ) :=
    (@isClosedCedent_cons ⟨u, B⟩ Γ).mpr ⟨hB, hΓ⟩
  have hL : ∀ C ∈ localFormulas u (⟨u, B⟩ ::ₘ Γ), C.IsClosed :=
    fun C hC => hΓB _ (mem_localFormulas.mp hC)
  have hL0 : ∀ C ∈ localFormulas u Γ, C.IsClosed :=
    fun C hC => hΓ _ (mem_localFormulas.mp hC)
  have hloc := ikt2_iff_trans (ikt2_bigAnd_perm (localFormulas_cons_here u B Γ) hL)
    (ikt2_iff_refl (Formula.isClosed_and hB (isClosed_bigAnd hL0)))
  have hfwd_eq :
      (fwdNeighbors u R).map (fun v => (lfm v (relComponent R v u) (⟨u, B⟩ ::ₘ Γ)).dia) =
      (fwdNeighbors u R).map (fun v => (lfm v (relComponent R v u) Γ).dia) := by
    refine List.map_congr_left fun v hv => ?_
    have hnot :=
      not_mem_relComponent_other hR (Or.inr (mem_fwdNeighbors.mp hv)) (Connected.refl _ u)
    rw [lfm_cons_not_mem hnot.2 hnot.1]
  have hbwd_eq :
      (bwdNeighbors u R).map (fun v => (lfm v (relComponent R v u) (⟨u, B⟩ ::ₘ Γ)).bdia) =
      (bwdNeighbors u R).map (fun v => (lfm v (relComponent R v u) Γ).bdia) := by
    refine List.map_congr_left fun v hv => ?_
    have hnot :=
      not_mem_relComponent_other hR (Or.inl (mem_bwdNeighbors.mp hv)) (Connected.refl _ u)
    rw [lfm_cons_not_mem hnot.2 hnot.1]
  rw [lfm_eq u R (⟨u, B⟩ ::ₘ Γ), lfm_eq u R Γ, hfwd_eq, hbwd_eq]
  set F := (bigAnd ((fwdNeighbors u R).map fun v => (lfm v (relComponent R v u) Γ).dia)).and
    (bigAnd ((bwdNeighbors u R).map fun v => (lfm v (relComponent R v u) Γ).bdia))
  have hF : F.IsClosed := Formula.isClosed_and
    (isClosed_bigAnd fun _ h => by
      rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact Formula.isClosed_dia (isClosed_lfm _ _ hΓ))
    (isClosed_bigAnd fun _ h => by
      rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact Formula.isClosed_bdia (isClosed_lfm _ _ hΓ))
  have hL0c : (bigAnd (localFormulas u Γ)).IsClosed := isClosed_bigAnd hL0
  exact ikt2_iff_trans (ikt2_iff_and_congr hloc (ikt2_iff_refl hF))
    (ikt2_iff_trans (ikt2_and_assoc hB hL0c hF) (ikt2_and_comm hB (Formula.isClosed_and hL0c hF)))

theorem lfm_cons_top {u : WorldSym} {R : RelCtx} {Γ : Cedent}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) :
    IKt2Provable ((lfm u R (⟨u, .top⟩ ::ₘ Γ)).iff (lfm u R Γ)) :=
  ikt2_iff_trans (lfm_cons_here hR hΓ Formula.isClosed_top) (ikt2_and_top_r (isClosed_lfm u R hΓ))

theorem lfm_cons_and {u : WorldSym} {R : RelCtx} {Γ : Cedent} {A B : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((lfm u R (⟨u, A.and B⟩ ::ₘ Γ)).iff (lfm u R (⟨u, A⟩ ::ₘ ⟨u, B⟩ ::ₘ Γ))) := by
  have hl := lfm_cons_here (u := u) hR hΓ (Formula.isClosed_and hA hB)
  have hr1 := lfm_cons_here (u := u) hR ((@isClosedCedent_cons ⟨u, B⟩ Γ).mpr ⟨hB, hΓ⟩) hA
  have hr2 := ikt2_iff_and_congr (lfm_cons_here (u := u) hR hΓ hB) (ikt2_iff_refl hA)
  have hassoc := ikt2_and_assoc (isClosed_lfm u R hΓ) hB hA
  have hcomm := ikt2_iff_and_congr (ikt2_iff_refl (isClosed_lfm u R hΓ)) (ikt2_and_comm hB hA)
  exact ikt2_iff_trans hl (ikt2_iff_symm (ikt2_iff_trans hr1 (ikt2_iff_trans hr2
    (ikt2_iff_trans hassoc hcomm))))

private theorem lfm_split_helper {u x : WorldSym} {R : RelCtx} {Γ : Cedent}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hx : ⟨u, x⟩ ∈ R ∨ ⟨x, u⟩ ∈ R)
    (hpermF : List.Perm (fwdNeighbors u R)
      (if (⟨u, x⟩ ∈ R) then x :: fwdNeighbors u (relComponent R u x)
       else fwdNeighbors u (relComponent R u x)))
    (hpermB : List.Perm (bwdNeighbors u R)
      (if (⟨x, u⟩ ∈ R) then x :: bwdNeighbors u (relComponent R u x)
       else bwdNeighbors u (relComponent R u x))) :
    IKt2Provable ((lfm u R Γ).iff ((lfm u (relComponent R u x) Γ).and
      (if (⟨u, x⟩ ∈ R) then (lfm x (relComponent R x u) Γ).dia
       else (lfm x (relComponent R x u) Γ).bdia))) := by
  classical
  have hF_congr : ∀ {L : List WorldSym}, (∀ y ∈ L, ⟨u, y⟩ ∈ relComponent R u x) →
      IKt2Provable
        ((bigAnd (L.map fun y => (lfm y (relComponent R y u) Γ).dia)).iff
         (bigAnd (L.map fun y => (lfm y (relComponent (relComponent R u x) y u) Γ).dia))) :=
    fun hL => ikt2_bigAnd_map_iff fun y hy =>
      ⟨Formula.isClosed_dia (isClosed_lfm _ _ hΓ), Formula.isClosed_dia (isClosed_lfm _ _ hΓ),
       relComponent_nested_distal hR hx (Or.inl (hL y hy)) ▸
         ikt2_iff_refl (Formula.isClosed_dia (isClosed_lfm _ _ hΓ))⟩
  have hB_congr : ∀ {L : List WorldSym}, (∀ y ∈ L, ⟨y, u⟩ ∈ relComponent R u x) →
      IKt2Provable
        ((bigAnd (L.map fun y => (lfm y (relComponent R y u) Γ).bdia)).iff
         (bigAnd (L.map fun y => (lfm y (relComponent (relComponent R u x) y u) Γ).bdia))) :=
    fun hL => ikt2_bigAnd_map_iff fun y hy =>
      ⟨Formula.isClosed_bdia (isClosed_lfm _ _ hΓ), Formula.isClosed_bdia (isClosed_lfm _ _ hΓ),
       relComponent_nested_distal hR hx (Or.inr (hL y hy)) ▸
         ikt2_iff_refl (Formula.isClosed_bdia (isClosed_lfm _ _ hΓ))⟩
  have hL_cl : (bigAnd (localFormulas u Γ)).IsClosed :=
    isClosed_bigAnd fun _ h => hΓ _ (mem_localFormulas.mp h)
  have hFc_cl : (bigAnd ((fwdNeighbors u (relComponent R u x)).map fun y =>
      (lfm y (relComponent (relComponent R u x) y u) Γ).dia)).IsClosed :=
    isClosed_bigAnd fun _ h => by
      rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact Formula.isClosed_dia (isClosed_lfm _ _ hΓ)
  have hBc_cl : (bigAnd ((bwdNeighbors u (relComponent R u x)).map fun y =>
      (lfm y (relComponent (relComponent R u x) y u) Γ).bdia)).IsClosed :=
    isClosed_bigAnd fun _ h => by
      rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact Formula.isClosed_bdia (isClosed_lfm _ _ hΓ)
  have hDx_cl : (lfm x (relComponent R x u) Γ).IsClosed := isClosed_lfm _ _ hΓ
  rw [lfm_eq u R Γ, lfm_eq u (relComponent R u x) Γ]
  by_cases hux : ⟨u, x⟩ ∈ R
  · have hxu : ⟨x, u⟩ ∉ R := fun hm => hR.2.1 ⟨u, x⟩ hux hm
    simp only [hux, hxu, ↓reduceIte] at hpermF hpermB ⊢
    have hf1 := ikt2_bigAnd_perm (hpermF.map fun y => (lfm y (relComponent R y u) Γ).dia)
      (fun _ h => by rcases List.mem_map.mp h with ⟨_, _, rfl⟩
                     exact Formula.isClosed_dia (isClosed_lfm _ _ hΓ))
    have hf2 := ikt2_iff_and_congr (ikt2_iff_refl (Formula.isClosed_dia hDx_cl))
      (hF_congr fun y hy => mem_fwdNeighbors.mp hy)
    have hb1 := ikt2_bigAnd_perm (hpermB.map fun y => (lfm y (relComponent R y u) Γ).bdia)
      (fun _ h => by rcases List.mem_map.mp h with ⟨_, _, rfl⟩
                     exact Formula.isClosed_bdia (isClosed_lfm _ _ hΓ))
    have hfb := ikt2_iff_and_congr (ikt2_iff_trans hf1 hf2)
      (ikt2_iff_trans hb1 (hB_congr fun y hy => mem_bwdNeighbors.mp hy))
    have hre := ikt2_iff_and_congr (ikt2_iff_refl hL_cl)
      (ikt2_iff_trans hfb (ikt2_and_assoc (Formula.isClosed_dia hDx_cl) hFc_cl hBc_cl))
    have hre3 := ikt2_iff_symm (ikt2_and_assoc hL_cl (Formula.isClosed_dia hDx_cl)
      (Formula.isClosed_and hFc_cl hBc_cl))
    have hre4 := ikt2_iff_and_congr (ikt2_and_comm hL_cl (Formula.isClosed_dia hDx_cl))
      (ikt2_iff_refl (Formula.isClosed_and hFc_cl hBc_cl))
    have hre5 := ikt2_and_assoc (Formula.isClosed_dia hDx_cl) hL_cl
      (Formula.isClosed_and hFc_cl hBc_cl)
    have hre6 := ikt2_and_comm (Formula.isClosed_dia hDx_cl)
      (Formula.isClosed_and hL_cl (Formula.isClosed_and hFc_cl hBc_cl))
    exact ikt2_iff_trans hre (ikt2_iff_trans hre3 (ikt2_iff_trans hre4 (ikt2_iff_trans hre5 hre6)))
  · have hxu : ⟨x, u⟩ ∈ R := hx.elim (fun h => absurd h hux) id
    simp only [hux, hxu, ↓reduceIte] at hpermF hpermB ⊢
    have hf1 := ikt2_bigAnd_perm (hpermF.map fun y => (lfm y (relComponent R y u) Γ).dia)
      (fun _ h => by rcases List.mem_map.mp h with ⟨_, _, rfl⟩
                     exact Formula.isClosed_dia (isClosed_lfm _ _ hΓ))
    have hb1 := ikt2_bigAnd_perm (hpermB.map fun y => (lfm y (relComponent R y u) Γ).bdia)
      (fun _ h => by rcases List.mem_map.mp h with ⟨_, _, rfl⟩
                     exact Formula.isClosed_bdia (isClosed_lfm _ _ hΓ))
    have hb2 := ikt2_iff_and_congr (ikt2_iff_refl (Formula.isClosed_bdia hDx_cl))
      (hB_congr fun y hy => mem_bwdNeighbors.mp hy)
    have hfb := ikt2_iff_and_congr
      (ikt2_iff_trans hf1 (hF_congr fun y hy => mem_fwdNeighbors.mp hy))
      (ikt2_iff_trans hb1 hb2)
    have hre1 := ikt2_iff_and_congr (ikt2_iff_refl hFc_cl)
      (ikt2_and_comm (Formula.isClosed_bdia hDx_cl) hBc_cl)
    have hre2 := ikt2_iff_symm (ikt2_and_assoc hFc_cl hBc_cl (Formula.isClosed_bdia hDx_cl))
    have hre3 := ikt2_iff_and_congr (ikt2_iff_refl hL_cl)
      (ikt2_iff_trans hfb (ikt2_iff_trans hre1 hre2))
    exact ikt2_iff_trans hre3
      (ikt2_iff_symm (ikt2_and_assoc hL_cl (Formula.isClosed_and hFc_cl hBc_cl)
        (Formula.isClosed_bdia hDx_cl)))

theorem lfm_split_fwd {u x : WorldSym} {R : RelCtx} {Γ : Cedent}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hx : ⟨u, x⟩ ∈ R) :
    IKt2Provable ((lfm u R Γ).iff
      ((lfm u (relComponent R u x) Γ).and (lfm x (relComponent R x u) Γ).dia)) := by
  classical
  have hpermF : List.Perm (fwdNeighbors u R) (x :: fwdNeighbors u (relComponent R u x)) := by
    refine (List.perm_ext_iff_of_nodup (fwdNeighbors_nodup u R)
      (List.nodup_cons.mpr ⟨fun hm => ?_, fwdNeighbors_nodup u _⟩)).mpr fun y => ?_
    · exact (mem_relWithout.mp (relComponent_subset R u x (mem_fwdNeighbors.mp hm))).2.1 rfl
    · simp only [List.mem_cons, mem_fwdNeighbors, mem_relComponent, mem_relWithout]
      constructor
      · intro hy
        by_cases hyx : y = x
        · exact Or.inl hyx
        · refine Or.inr ⟨⟨hy, fun he => hyx (congrArg RelAtom.dst he), fun he => ?_⟩,
            Connected.refl _ u⟩
          exact hR.1 ⟨u, x⟩ hx (congrArg RelAtom.src he)
      · rintro (rfl | ⟨⟨hy, _, _⟩, _⟩) <;> assumption
  have hpermB : List.Perm (bwdNeighbors u R) (bwdNeighbors u (relComponent R u x)) := by
    refine (List.perm_ext_iff_of_nodup (bwdNeighbors_nodup u R) (bwdNeighbors_nodup u _)).mpr
      fun y => ?_
    simp only [mem_bwdNeighbors, mem_relComponent, mem_relWithout]
    constructor
    · intro hy
      have hne_yx : y ≠ x := fun h => hR.2.1 ⟨u, x⟩ hx (h ▸ hy)
      refine ⟨⟨hy, fun he => hR.1 ⟨u, x⟩ hx (congrArg RelAtom.dst he),
        fun he => hne_yx (congrArg RelAtom.src he)⟩, ?_⟩
      exact Connected.rel (mem_relWithout.mpr ⟨hy,
        fun he => hR.1 ⟨u, x⟩ hx (congrArg RelAtom.dst he),
        fun he => hne_yx (congrArg RelAtom.src he)⟩)
    · rintro ⟨⟨hy, _, _⟩, _⟩; exact hy
  have hxu : ⟨x, u⟩ ∉ R := fun hm => hR.2.1 ⟨u, x⟩ hx hm
  simpa [hx, hxu] using lfm_split_helper hR hΓ (Or.inl hx) (by simpa [hx] using hpermF)
    (by simpa [hxu] using hpermB)

theorem lfm_split_bwd {u x : WorldSym} {R : RelCtx} {Γ : Cedent}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hx : ⟨x, u⟩ ∈ R) :
    IKt2Provable ((lfm u R Γ).iff
      ((lfm u (relComponent R u x) Γ).and (lfm x (relComponent R x u) Γ).bdia)) := by
  classical
  have hpermF : List.Perm (fwdNeighbors u R) (fwdNeighbors u (relComponent R u x)) := by
    refine (List.perm_ext_iff_of_nodup (fwdNeighbors_nodup u R) (fwdNeighbors_nodup u _)).mpr
      fun y => ?_
    simp only [mem_fwdNeighbors, mem_relComponent, mem_relWithout]
    constructor
    · intro hy
      have hne_yx : y ≠ x := fun h => hR.2.1 ⟨x, u⟩ hx (h ▸ hy)
      refine ⟨⟨hy, fun he => hne_yx (congrArg RelAtom.dst he),
        fun he => hR.1 ⟨x, u⟩ hx (congrArg RelAtom.src he).symm⟩, Connected.refl _ u⟩
    · rintro ⟨⟨hy, _, _⟩, _⟩; exact hy
  have hpermB : List.Perm (bwdNeighbors u R) (x :: bwdNeighbors u (relComponent R u x)) := by
    refine (List.perm_ext_iff_of_nodup (bwdNeighbors_nodup u R)
      (List.nodup_cons.mpr ⟨fun hm => ?_, bwdNeighbors_nodup u _⟩)).mpr fun y => ?_
    · exact (mem_relWithout.mp (relComponent_subset R u x (mem_bwdNeighbors.mp hm))).2.2 rfl
    · simp only [List.mem_cons, mem_bwdNeighbors, mem_relComponent, mem_relWithout]
      constructor
      · intro hy
        by_cases hyx : y = x
        · exact Or.inl hyx
        · refine Or.inr ⟨⟨hy, fun he => ?_, fun he => hyx (congrArg RelAtom.src he)⟩, ?_⟩
          · exact hR.1 ⟨x, u⟩ hx (congrArg RelAtom.dst he).symm
          · exact Connected.rel (mem_relWithout.mpr ⟨hy,
              fun he => hR.1 ⟨x, u⟩ hx (congrArg RelAtom.dst he).symm,
              fun he => hyx (congrArg RelAtom.src he)⟩)
      · rintro (rfl | ⟨⟨hy, _, _⟩, _⟩) <;> assumption
  have hux : ⟨u, x⟩ ∉ R := fun hm => hR.2.1 ⟨x, u⟩ hx hm
  simpa [hux, hx] using lfm_split_helper hR hΓ (Or.inr hx) (by simpa [hux] using hpermF)
    (by simpa [hx] using hpermB)

end

end Papers.arxiv_2602_06253
