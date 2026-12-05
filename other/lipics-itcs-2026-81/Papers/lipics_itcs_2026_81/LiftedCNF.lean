module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Alexander Knop,
   "Supercritical Tradeoff Between Size and Depth for Resolution over Parities",
   lipics-itcs-2026-81, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.81. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_81.ResXor
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Data.List.Dedup

/-!
# Lifted CNF Formulas (`φ ∘ g`) and Resolution Upper Bound (`Lemma 6`)

This module formalizes Section 2.3 of `lipics-itcs-2026-81`:
* Block gadgets `forbidBlockClause`, `literalLift`, `clauseLift`, and lifted CNFs `cnfLift φ g`.
* Induced unlifted assignments `liftAssign` and evaluation soundness (`cnfLift_eval`).
* `Lemma 6` (`lemma6_lifted_resolution`): size `S * 2^((w + 1) * ℓ + 1)` and width `(w + 1) * ℓ`
  Resolution simulation of `φ ∘ g` from a size-`S`, width-`w` Resolution refutation of `φ`.
-/

public section

namespace Papers.lipics_itcs_2026_81

open Cslib.Logic.PL

section LiftedCNF

variable {V : Type*}

/-- All Boolean tuples of length `ℓ`, enumerated as a list of length `2^ℓ`. -/
def allBoolTuples : (ℓ : ℕ) → List (Fin ℓ → Bool)
  | 0 => [Fin.elim0]
  | ℓ + 1 =>
    (allBoolTuples ℓ).map (Fin.cons false) ++ (allBoolTuples ℓ).map (Fin.cons true)

@[simp] theorem allBoolTuples_length (ℓ : ℕ) : (allBoolTuples ℓ).length = 2 ^ ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    simp [allBoolTuples, ih, pow_succ, mul_two]

theorem mem_allBoolTuples (ℓ : ℕ) (u : Fin ℓ → Bool) : u ∈ allBoolTuples ℓ := by
  induction ℓ with
  | zero =>
    have : u = Fin.elim0 := funext fun i => i.elim0
    simp [allBoolTuples, this]
  | succ ℓ ih =>
    have hu : u = Fin.cons (u 0) (fun j => u j.succ) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [hu, allBoolTuples, List.mem_append]
    cases u 0
    · exact Or.inl (List.mem_map.2 ⟨_, ih _, rfl⟩)
    · exact Or.inr (List.mem_map.2 ⟨_, ih _, rfl⟩)

/-- Canonical clause on block `v` forbidding tuple `u : Fin ℓ → Bool`. -/
@[expose] def forbidBlockClause (v : V) {ℓ : ℕ} (u : Fin ℓ → Bool) : Clause (V × Fin ℓ) :=
  List.ofFn (fun j : Fin ℓ => ((v, j), !u j))

theorem forbidBlockClause_eval_eq_false_iff (v : V) {ℓ : ℕ} (u : Fin ℓ → Bool)
    (σ : (V × Fin ℓ) → Bool) :
    (forbidBlockClause v u).eval σ = false ↔ (fun j => σ (v, j)) = u := by
  rw [Clause.eval_eq_false_iff]
  simp only [forbidBlockClause, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    Bool.not_not]
  constructor
  · intro h; ext j; exact h j
  · intro h j; exact congrFun h j

theorem forbidBlockClause_length (v : V) {ℓ : ℕ} (u : Fin ℓ → Bool) :
    (forbidBlockClause v u).length = ℓ := by
  simp [forbidBlockClause]

/-- Canonical CNF encoding `l ∘ g` for a literal `l = (v, b)` and gadget `g`. -/
@[expose] def literalLift (l : Literal V) {ℓ : ℕ} (g : (Fin ℓ → Bool) → Bool) : CNF (V × Fin ℓ) :=
  ((allBoolTuples ℓ).filter (fun u => g u != l.2)).map (forbidBlockClause l.1)

theorem mem_literalLift_iff {ℓ : ℕ} {l : Literal V} {g : (Fin ℓ → Bool) → Bool}
    {d : Clause (V × Fin ℓ)} :
    d ∈ literalLift l g ↔ ∃ u : Fin ℓ → Bool, g u ≠ l.2 ∧ forbidBlockClause l.1 u = d := by
  simp only [literalLift, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨u, ⟨_, hgu⟩, rfl⟩; exact ⟨u, hgu, rfl⟩
  · rintro ⟨u, hgu, rfl⟩; exact ⟨u, ⟨mem_allBoolTuples ℓ u, hgu⟩, rfl⟩

/-- Canonical CNF encoding `c ∘ g` for a clause `c`. -/
@[expose] def clauseLift (c : Clause V) {ℓ : ℕ} (g : (Fin ℓ → Bool) → Bool) : CNF (V × Fin ℓ) :=
  c.foldr (fun l acc => (literalLift l g).flatMap (fun d₁ => acc.map (fun d₂ => d₁ ++ d₂))) [[]]

theorem clauseLift_nil {ℓ : ℕ} (g : (Fin ℓ → Bool) → Bool) :
    clauseLift ([] : Clause V) g = [[]] := rfl

theorem clauseLift_cons {ℓ : ℕ} (l : Literal V) (c : Clause V) (g : (Fin ℓ → Bool) → Bool) :
    clauseLift (l :: c) g =
      (literalLift l g).flatMap (fun d₁ => (clauseLift c g).map (fun d₂ => d₁ ++ d₂)) := rfl

/-- Lifted CNF formula `φ ∘ g`. -/
@[expose] def cnfLift (φ : CNF V) {ℓ : ℕ} (g : (Fin ℓ → Bool) → Bool) : CNF (V × Fin ℓ) :=
  φ.flatMap (fun c => clauseLift c g)

theorem cnfLift_nil {ℓ : ℕ} (g : (Fin ℓ → Bool) → Bool) :
    cnfLift ([] : CNF V) g = [] := rfl

theorem cnfLift_cons {ℓ : ℕ} (c : Clause V) (φ : CNF V) (g : (Fin ℓ → Bool) → Bool) :
    cnfLift (c :: φ) g = clauseLift c g ++ cnfLift φ g := rfl

theorem mem_cnfLift_iff {ℓ : ℕ} {φ : CNF V} {g : (Fin ℓ → Bool) → Bool}
    {d : Clause (V × Fin ℓ)} :
    d ∈ cnfLift φ g ↔ ∃ c ∈ φ, d ∈ clauseLift c g := by
  simp [cnfLift]

/-- Induced unlifted assignment `x ↦ g(σ|_{x × [ℓ]})`. -/
@[expose] def liftAssign {ℓ : ℕ} (g : (Fin ℓ → Bool) → Bool) (σ : (V × Fin ℓ) → Bool) : V → Bool :=
  fun v => g (fun j => σ (v, j))

theorem liftAssign_apply {ℓ : ℕ} (g : (Fin ℓ → Bool) → Bool) (σ : (V × Fin ℓ) → Bool) (v : V) :
    liftAssign g σ v = g (fun j => σ (v, j)) := rfl

theorem literalLift_eval {ℓ : ℕ} (l : Literal V) (g : (Fin ℓ → Bool) → Bool)
    (σ : (V × Fin ℓ) → Bool) :
    (literalLift l g).eval σ = Literal.eval (liftAssign g σ) l := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, Literal.eval_eq_true_iff]
  simp only [literalLift, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq,
    forall_exists_index, and_imp]
  constructor
  · intro h
    by_contra hne
    have hfalse := h (forbidBlockClause l.1 (fun j => σ (l.1, j))) (fun j => σ (l.1, j))
      (mem_allBoolTuples ℓ _) hne rfl
    have hff : (forbidBlockClause l.1 (fun j => σ (l.1, j))).eval σ = false :=
      (forbidBlockClause_eval_eq_false_iff _ _ _).2 rfl
    rw [hff] at hfalse
    cases hfalse
  · rintro heq c u _ hne rfl
    rw [← Bool.not_eq_false]
    intro hfalse
    have hu := (forbidBlockClause_eval_eq_false_iff _ _ _).1 hfalse
    apply hne
    rw [← hu]
    exact heq

theorem clauseLift_eval {ℓ : ℕ} (c : Clause V) (g : (Fin ℓ → Bool) → Bool)
    (σ : (V × Fin ℓ) → Bool) :
    (clauseLift c g).eval σ = c.eval (liftAssign g σ) := by
  induction c with
  | nil => simp [clauseLift]
  | cons l ls ih =>
    rw [clauseLift, List.foldr_cons]
    change CNF.eval σ ((literalLift l g).flatMap
        (fun d₁ => (clauseLift ls g).map (fun d₂ => d₁ ++ d₂))) =
      Clause.eval (liftAssign g σ) (l :: ls)
    rw [Clause.eval_cons, ← literalLift_eval l g σ, ← ih]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, CNF.eval_flatMap_eq_true_iff]
    constructor
    · intro h
      by_cases hl : (literalLift l g).eval σ = true
      · exact Or.inl hl
      · right
        have hl' : ¬ CNF.eval σ (literalLift l g) = true := by simp [hl]
        rw [CNF.eval_eq_true_iff] at hl'
        push Not at hl'
        obtain ⟨d₁, hd₁, hd₁f⟩ := hl'
        have hd₁_false : d₁.eval σ = false := by cases h1 : d₁.eval σ <;> simp_all
        have h2 := h d₁ hd₁
        rw [CNF.eval_map_eq_true_iff] at h2
        rw [CNF.eval_eq_true_iff]
        intro d₂ hd₂
        have happ := h2 d₂ hd₂
        simp only [Clause.eval, List.any_append] at happ ⊢
        dsimp only [Clause.eval] at hd₁_false
        rw [hd₁_false, Bool.false_or] at happ
        exact happ
    · intro h d₁ hd₁
      rw [CNF.eval_map_eq_true_iff]
      intro d₂ hd₂
      simp only [Clause.eval, List.any_append]
      rcases h with hl | hls
      · rw [CNF.eval_eq_true_iff] at hl
        simp [Clause.eval] at hl
        simp [hl d₁ hd₁]
      · rw [CNF.eval_eq_true_iff] at hls
        simp [Clause.eval] at hls
        simp [hls d₂ hd₂]

theorem cnfLift_eval {ℓ : ℕ} (φ : CNF V) (g : (Fin ℓ → Bool) → Bool) (σ : (V × Fin ℓ) → Bool) :
    (cnfLift φ g).eval σ = φ.eval (liftAssign g σ) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [cnfLift, List.mem_flatMap, forall_exists_index, and_imp]
  constructor
  · intro h c hc
    rw [← clauseLift_eval c g σ, CNF.eval_eq_true_iff]
    intro d hd
    exact h d c hc hd
  · intro h d c hc hd
    have hcl : (clauseLift c g).eval σ = true := by
      rw [clauseLift_eval]; exact h c hc
    exact (CNF.eval_eq_true_iff σ _).1 hcl d hd

theorem mem_clauseLift_length_le {ℓ : ℕ} (c : Clause V) (g : (Fin ℓ → Bool) → Bool)
    {d : Clause (V × Fin ℓ)} (hd : d ∈ clauseLift c g) : d.length ≤ c.length * ℓ := by
  induction c generalizing d with
  | nil =>
    simp only [clauseLift, List.foldr_nil, List.mem_singleton] at hd
    subst hd; simp
  | cons l ls ih =>
    rw [clauseLift, List.foldr_cons] at hd
    change d ∈ (literalLift l g).flatMap (fun d₁ => (clauseLift ls g).map (fun d₂ => d₁ ++ d₂))
      at hd
    simp only [List.mem_flatMap, List.mem_map] at hd
    rcases hd with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    simp only [literalLift, List.mem_map] at hd₁
    rcases hd₁ with ⟨u, _, rfl⟩
    rw [List.length_append, forbidBlockClause_length]
    have ih₂ := ih hd₂
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem clauseLift_length_le {ℓ : ℕ} (c : Clause V) (g : (Fin ℓ → Bool) → Bool) :
    (clauseLift c g).length ≤ 2 ^ (c.length * ℓ) := by
  induction c with
  | nil => simp [clauseLift]
  | cons l ls ih =>
    rw [clauseLift, List.foldr_cons]
    change ((literalLift l g).flatMap
        (fun d₁ => (clauseLift ls g).map (fun d₂ => d₁ ++ d₂))).length ≤
      2 ^ ((l :: ls).length * ℓ)
    have hfm : ∀ (xs : List (Clause (V × Fin ℓ)))
        (f : Clause (V × Fin ℓ) → List (Clause (V × Fin ℓ))) (m : ℕ),
        (∀ x ∈ xs, (f x).length ≤ m) → (xs.flatMap f).length ≤ xs.length * m := by
      intro xs f m hm
      induction xs with
      | nil => simp
      | cons x xs ihxs =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hx := hm x List.mem_cons_self
        have hxs := ihxs fun y hy => hm y (List.mem_cons_of_mem _ hy)
        omega
    have hlit : (literalLift l g).length ≤ 2 ^ ℓ := by
      rw [literalLift, List.length_map]
      exact (List.length_filter_le _ _).trans (allBoolTuples_length ℓ).le
    refine (hfm _ _ (clauseLift ls g).length (fun _ _ => by simp)).trans ?_
    refine (Nat.mul_le_mul hlit ih).trans ?_
    rw [← pow_add, List.length_cons, Nat.succ_mul]
    exact Nat.le_of_eq (congrArg (2 ^ ·) (Nat.add_comm ℓ _))

/-- Subclause-invariant resolution tree over block `v` (`Fin ℓ`): starting from a proof `ls₀`
that already contains a clause subsuming `base ++ forbidBlockClause v u` for every
`u : Fin ℓ → Bool`, adds at most `2^k - 1` new resolution lines to derive a clause subsuming
`base ++ prefix(ℓ - k)`. -/
private theorem derives_by_block_tree [DecidableEq V] {ℓ : ℕ} {ψ : CNF (V × Fin ℓ)} (v : V)
    (base : Clause (V × Fin ℓ))
    (w : ℕ) (hbase : base.width ≤ w) (ls₀ : List (Clause (V × Fin ℓ))) (hls₀ : ψ.IsProof ls₀)
    (hw₀ : ∀ c ∈ ls₀, c.width ≤ w + ℓ) (k : ℕ) (hk : k ≤ ℓ)
    (hleaves : ∀ u : Fin ℓ → Bool,
      ∃ d ∈ ls₀, ∀ l ∈ d, l ∈ base ∨ l ∈ forbidBlockClause v u) :
    ∀ prefix_u : (i : Fin ℓ) → i.1 < ℓ - k → Bool,
      ∃ (ext : List (Clause (V × Fin ℓ))) (d : Clause (V × Fin ℓ)),
        ψ.IsProof (ext ++ ls₀) ∧ d ∈ (ext ++ ls₀) ∧
        (∀ l ∈ d, l ∈ base ∨ ∃ i : Fin ℓ, ∃ hi : i.1 < ℓ - k,
          l = ((v, i), !(prefix_u i hi))) ∧
        ext.length + 1 ≤ 2 ^ k ∧
        ∀ c ∈ ext, c.width ≤ w + ℓ := by
  induction k generalizing ls₀ with
  | zero =>
    intro prefix_u
    let u : Fin ℓ → Bool := fun i => prefix_u i (by omega)
    obtain ⟨d, hd, hsub_d⟩ := hleaves u
    refine ⟨[], d, hls₀, hd, fun l hl => ?_, by simp, fun _ h => by simp at h⟩
    rcases hsub_d l hl with h | h
    · exact Or.inl h
    · right
      simp only [forbidBlockClause, List.mem_ofFn] at h
      rcases h with ⟨i, rfl⟩
      exact ⟨i, by omega, rfl⟩
  | succ k ih =>
    intro prefix_u
    have hk' : k ≤ ℓ := Nat.le_of_lt hk
    have hlt : ℓ - (k + 1) < ℓ := by omega
    let pivot : Fin ℓ := ⟨ℓ - (k + 1), hlt⟩
    let mkExt (b : Bool) : (i : Fin ℓ) → i.1 < ℓ - k → Bool := fun i hi =>
      if hlti : i.1 < ℓ - (k + 1) then prefix_u i hlti else b
    obtain ⟨ext₀, d₀, hproof₀, hd₀, hsub₀, hl₀, hw_ext₀⟩ :=
      ih ls₀ hls₀ hw₀ hk' hleaves (mkExt false)
    have hw_comb₀ : ∀ c ∈ ext₀ ++ ls₀, c.width ≤ w + ℓ := fun c hc => by
      rcases List.mem_append.1 hc with h | h
      · exact hw_ext₀ c h
      · exact hw₀ c h
    have hleaves₁ : ∀ u : Fin ℓ → Bool,
        ∃ d ∈ ext₀ ++ ls₀, ∀ l ∈ d, l ∈ base ∨ l ∈ forbidBlockClause v u := by
      intro u
      obtain ⟨d, hd, hsub⟩ := hleaves u
      exact ⟨d, List.mem_append_right _ hd, hsub⟩
    obtain ⟨ext₁, d₁, hproof₁, hd₁, hsub₁, hl₁, hw_ext₁⟩ :=
      ih (ext₀ ++ ls₀) hproof₀ hw_comb₀ hk' hleaves₁ (mkExt true)
    have hstep_sub : ∀ (d : Clause (V × Fin ℓ)) (b : Bool),
        (∀ l ∈ d, l ∈ base ∨ ∃ i : Fin ℓ, ∃ hi : i.1 < ℓ - k,
          l = ((v, i), !(mkExt b i hi))) →
        ((v, pivot), !b) ∉ d →
        ∀ l ∈ d, l ∈ base ∨ ∃ i : Fin ℓ, ∃ hi : i.1 < ℓ - (k + 1),
          l = ((v, i), !(prefix_u i hi)) := by
      intro d b hsub hnot l hl
      rcases hsub l hl with hb | ⟨i, hi, rfl⟩
      · exact Or.inl hb
      · by_cases hlti : i.1 < ℓ - (k + 1)
        · right; refine ⟨i, hlti, ?_⟩
          simp [mkExt, hlti]
        · have heq : i = pivot := Fin.ext (by change i.1 = ℓ - (k + 1); omega)
          subst heq
          exfalso
          apply hnot
          convert hl using 2
          simp [mkExt, pivot]
    have hpow_le : ∀ n, n + 1 ≤ 2 ^ k → n + 1 ≤ 2 ^ (k + 1) := fun _ hn =>
      hn.trans (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases hp₀ : ((v, pivot), true) ∈ d₀
    · by_cases hp₁ : ((v, pivot), false) ∈ d₁
      · let d := d₀.resolvent d₁ (v, pivot)
        have hd₀' : d₀ ∈ ext₁ ++ (ext₀ ++ ls₀) := List.mem_append_right _ hd₀
        have hres_proof : ψ.IsProof (d :: (ext₁ ++ ext₀) ++ ls₀) := by
          have hseq : d :: (ext₁ ++ ext₀) ++ ls₀ = d :: (ext₁ ++ (ext₀ ++ ls₀)) := by
            simp [List.append_assoc]
          rw [hseq]
          exact hproof₁.resolvent (v, pivot) hd₀' hd₁ hp₀ hp₁
        have hsub_d : ∀ l ∈ d, l ∈ base ∨ ∃ i : Fin ℓ, ∃ hi : i.1 < ℓ - (k + 1),
            l = ((v, i), !(prefix_u i hi)) := by
          intro l hl
          rcases Clause.mem_resolvent.1 hl with ⟨hl₀', hne⟩ | ⟨hl₁', hne⟩
          · rcases hsub₀ l hl₀' with hb | ⟨i, hi, rfl⟩
            · exact Or.inl hb
            · by_cases hlti : i.1 < ℓ - (k + 1)
              · right; exact ⟨i, hlti, by simp [mkExt, hlti]⟩
              · exfalso; apply hne
                have heq : i = pivot := Fin.ext (by change i.1 = ℓ - (k + 1); omega)
                subst heq; simp [mkExt, pivot]
          · rcases hsub₁ l hl₁' with hb | ⟨i, hi, rfl⟩
            · exact Or.inl hb
            · by_cases hlti : i.1 < ℓ - (k + 1)
              · right; exact ⟨i, hlti, by simp [mkExt, hlti]⟩
              · exfalso; apply hne
                have heq : i = pivot := Fin.ext (by change i.1 = ℓ - (k + 1); omega)
                subst heq; simp [mkExt, pivot]
        have hd_width : d.width ≤ w + ℓ := by
          have hdsub : d.toFinset ⊆
              base.toFinset ∪ (Finset.univ : Finset (Fin (ℓ - (k + 1)))).image (fun i =>
                ((v, ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩),
                  !(prefix_u ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ i.2))) := by
            intro l hl
            rcases hsub_d l (List.mem_toFinset.1 hl) with hb | ⟨i, hi, rfl⟩
            · exact Finset.mem_union_left _ (List.mem_toFinset.2 hb)
            · refine Finset.mem_union_right _ (Finset.mem_image.2
                ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩)
          calc d.width ≤ (base.toFinset ∪ _).card := Finset.card_le_card hdsub
            _ ≤ base.width + ((Finset.univ : Finset (Fin (ℓ - (k + 1)))).image _).card :=
              Finset.card_union_le _ _
            _ ≤ w + (ℓ - (k + 1)) := Nat.add_le_add hbase
              (Finset.card_image_le.trans (by simp))
            _ ≤ w + ℓ := Nat.add_le_add_left (Nat.sub_le _ _) w
        refine ⟨d :: (ext₁ ++ ext₀), d, hres_proof, List.mem_cons_self, hsub_d, ?_, ?_⟩
        · simp only [List.length_cons, List.length_append, pow_succ, mul_two]
          omega
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hd_width
          · rcases List.mem_append.1 hc with hc | hc
            · exact hw_ext₁ c hc
            · exact hw_ext₀ c hc
      · refine ⟨ext₁ ++ ext₀, d₁, by simpa [List.append_assoc] using hproof₁,
          by simpa [List.append_assoc] using hd₁, hstep_sub d₁ true hsub₁ (by simpa using hp₁),
          ?_, ?_⟩
        · simp only [List.length_append, pow_succ, mul_two]
          omega
        · intro c hc
          rcases List.mem_append.1 hc with hc | hc
          · exact hw_ext₁ c hc
          · exact hw_ext₀ c hc
    · refine ⟨ext₀, d₀, hproof₀, hd₀, hstep_sub d₀ false hsub₀ (by simpa using hp₀),
        hpow_le _ hl₀, hw_ext₀⟩

private theorem clauseLift_mono_subset {ℓ : ℕ} (g : (Fin ℓ → Bool) → Bool)
    (c₁ c₂ : Clause V) (hs : ∀ x ∈ c₁, x ∈ c₂)
    {e₂ : Clause (V × Fin ℓ)} (he₂ : e₂ ∈ clauseLift c₂ g) :
    ∃ a ∈ clauseLift c₁ g, ∀ y ∈ a, y ∈ e₂ := by
  induction c₁ with
  | nil => exact ⟨[], by simp [clauseLift], fun _ hy => by simp at hy⟩
  | cons u us ih =>
    obtain ⟨a₂, ha₂, ha₂s⟩ := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    have extract_lit : ∀ (c' : Clause V) (e' : Clause (V × Fin ℓ)),
        e' ∈ clauseLift c' g → u ∈ c' →
        ∃ d' ∈ literalLift u g, ∀ y ∈ d', y ∈ e' := by
      intro c' e' he' hu'
      induction c' generalizing e' with
      | nil => simp at hu'
      | cons u' us' ihc =>
        rw [clauseLift, List.foldr_cons] at he'
        simp only [List.mem_flatMap, List.mem_map] at he'
        rcases he' with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
        rcases List.mem_cons.1 hu' with rfl | hu'
        · exact ⟨d₁, hd₁, fun y hy => List.mem_append_left _ hy⟩
        · obtain ⟨d', hd', hdy⟩ := ihc d₂ hd₂ hu'
          exact ⟨d', hd', fun y hy => List.mem_append_right _ (hdy y hy)⟩
    obtain ⟨d₁, hd₁, hd₁s⟩ := extract_lit c₂ e₂ he₂ (hs u List.mem_cons_self)
    refine ⟨d₁ ++ a₂, ?_, fun y hy => ?_⟩
    · rw [clauseLift, List.foldr_cons]
      exact List.mem_flatMap.2 ⟨d₁, hd₁, List.mem_map.2 ⟨a₂, ha₂, rfl⟩⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hd₁s y hy
      · exact ha₂s y hy

/-- `clauseLift c.dedup g` covers the exact same assignments / clauses as `clauseLift c g`. -/
private theorem clauseLift_dedup_subset [DecidableEq V] {ℓ : ℕ} (c : Clause V)
    (g : (Fin ℓ → Bool) → Bool) {e : Clause (V × Fin ℓ)} (he : e ∈ clauseLift c.dedup g) :
    ∃ a ∈ clauseLift c g, ∀ x ∈ a, x ∈ e :=
  clauseLift_mono_subset g c c.dedup (fun _ hx => List.mem_dedup.2 hx) he

private theorem clauseLift_length_dedup_le [DecidableEq V] {ℓ : ℕ} (c : Clause V)
    (g : (Fin ℓ → Bool) → Bool) :
    (clauseLift c.dedup g).length ≤ 2 ^ (c.width * ℓ) := by
  have hle := clauseLift_length_le c.dedup g
  have hclen : c.dedup.length = c.width := by
    rw [Clause.width, ← List.toFinset_dedup]
    exact (List.toFinset_card_of_nodup (List.nodup_dedup c)).symm
  rwa [hclen] at hle

private theorem mem_clauseLift_dedup_width_le [DecidableEq V] {ℓ : ℕ} (c : Clause V)
    (g : (Fin ℓ → Bool) → Bool)
    {e : Clause (V × Fin ℓ)} (he : e ∈ clauseLift c.dedup g) : e.width ≤ c.width * ℓ := by
  have hlen := mem_clauseLift_length_le c.dedup g he
  have hclen : c.dedup.length = c.width := by
    rw [Clause.width, ← List.toFinset_dedup]
    exact (List.toFinset_card_of_nodup (List.nodup_dedup c)).symm
  have hw : e.width ≤ e.length := List.toFinset_card_le e
  exact hw.trans (hclen ▸ hlen)

private theorem clauseLift_insert_of_mem [DecidableEq V] {ℓ : ℕ} (c : Clause V)
    (g : (Fin ℓ → Bool) → Bool)
    {l : Literal V} (_hl : l ∈ c) {d : Clause (V × Fin ℓ)} (hd : d ∈ literalLift l g) :
    ∀ e ∈ clauseLift (c.filter (· ≠ l)).dedup g,
      ∃ e' ∈ clauseLift c.dedup g, ∀ x ∈ e', x ∈ e ∨ x ∈ d := by
  intro e he
  have hsub : ∀ x ∈ c.dedup, x ∈ l :: (c.filter (· ≠ l)).dedup := by
    intro x hx
    rw [List.mem_dedup] at hx
    rw [List.mem_cons, List.mem_dedup, List.mem_filter]
    by_cases hxl : x = l
    · exact Or.inl hxl
    · exact Or.inr ⟨hx, by simpa using hxl⟩
  have hcomb : d ++ e ∈ clauseLift (l :: (c.filter (· ≠ l)).dedup) g := by
    rw [clauseLift, List.foldr_cons]
    exact List.mem_flatMap.2 ⟨d, hd, List.mem_map.2 ⟨e, he, rfl⟩⟩
  obtain ⟨e', he', he's⟩ := clauseLift_mono_subset g c.dedup _ hsub hcomb
  refine ⟨e', he', fun y hy => ?_⟩
  rcases List.mem_append.1 (he's y hy) with hy | hy
  · exact Or.inr hy
  · exact Or.inl hy

private theorem clauseLift_split_append [DecidableEq V] {ℓ : ℕ} (c₁ c₂ : Clause V)
    (g : (Fin ℓ → Bool) → Bool)
    {e : Clause (V × Fin ℓ)} (he : e ∈ clauseLift (c₁ ++ c₂).dedup g) :
    ∃ e₁ ∈ clauseLift c₁.dedup g, ∃ e₂ ∈ clauseLift c₂.dedup g,
      (∀ x ∈ e₁, x ∈ e) ∧ (∀ x ∈ e₂, x ∈ e) := by
  obtain ⟨e₁, he₁, hs₁⟩ := clauseLift_mono_subset g c₁.dedup (c₁ ++ c₂).dedup
    (fun x hx => List.mem_dedup.2 (List.mem_append_left _ (List.mem_dedup.1 hx))) he
  obtain ⟨e₂, he₂, hs₂⟩ := clauseLift_mono_subset g c₂.dedup (c₁ ++ c₂).dedup
    (fun x hx => List.mem_dedup.2 (List.mem_append_right _ (List.mem_dedup.1 hx))) he
  exact ⟨e₁, he₁, e₂, he₂, hs₁, hs₂⟩

/-- **Lemma 6** (Lifted Resolution upper bound): if `φ` has a resolution refutation of size `S`
and width `w`, then `φ ∘ g` has a resolution refutation of size at most
`S * 2 ^ ((w + 1) * ℓ + 1)` and width at most `(w + 1) * ℓ`. -/
theorem lemma6_lifted_resolution [DecidableEq V] {φ : CNF V} {ℓ : ℕ} (g : (Fin ℓ → Bool) → Bool)
    {S w : ℕ} (h : ResProof.RefutableInSizeWidth φ S w) :
    ResProof.RefutableInSizeWidth (cnfLift φ g) (S * 2 ^ ((w + 1) * ℓ + 1)) ((w + 1) * ℓ) := by
  classical
  obtain ⟨p, hp_ref, hp_size, hp_width⟩ := h
  obtain ⟨hp_pos, hp_nil⟩ := hp_ref
  let B : ℕ := 2 ^ ((w + 1) * ℓ + 1)
  have hprefix : ∀ k ≤ p.size,
      ∃ ls : List (Clause (V × Fin ℓ)), (cnfLift φ g).IsProof ls ∧
        ls.length ≤ k * B ∧ (∀ c ∈ ls, c.width ≤ (w + 1) * ℓ) ∧
        ∀ i : Fin p.size, i.1 < k →
          ∀ e ∈ clauseLift (p.clause i).dedup g, ∃ d ∈ ls, ∀ l ∈ d, l ∈ e := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨[], CNF.IsProof.nil, by simp, fun _ h => by simp at h,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨ls, hls, hlen, hwd, hcov⟩ := ih (Nat.le_of_lt hk)
      let idx : Fin p.size := ⟨k, hk⟩
      have hidx_w : (p.clause idx).width ≤ w := (p.clause_width_le_width idx).trans hp_width
      have htarg_len : (clauseLift (p.clause idx).dedup g).length ≤ 2 ^ (w * ℓ) :=
        (clauseLift_length_dedup_le (p.clause idx) g).trans
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right ℓ hidx_w))
      have htarg_w : ∀ e ∈ clauseLift (p.clause idx).dedup g, e.width ≤ w * ℓ := fun e he =>
        (mem_clauseLift_dedup_width_le (p.clause idx) g he).trans
          (Nat.mul_le_mul_right ℓ hidx_w)
      have hv := p.valid idx
      cases hpar : p.parents idx with
      | none =>
        rw [hpar] at hv
        have hstep : ∀ ts : List (Clause (V × Fin ℓ)),
            (∀ e ∈ ts, (∃ a ∈ cnfLift φ g, ∀ l ∈ a, l ∈ e) ∧ e.width ≤ w * ℓ) →
            ∃ ext : List (Clause (V × Fin ℓ)), (cnfLift φ g).IsProof (ext ++ ls) ∧
              ext.length ≤ ts.length ∧
              (∀ c ∈ ext, c.width ≤ (w + 1) * ℓ) ∧
              ∀ e ∈ ts, ∃ d ∈ (ext ++ ls), ∀ l ∈ d, l ∈ e := by
          intro ts hts
          induction ts with
          | nil => exact ⟨[], hls, by simp, fun _ h => by simp at h, fun _ h => by simp at h⟩
          | cons e ts ihts =>
            obtain ⟨ext, hex_p, hex_len, hex_w, hex_cov⟩ :=
              ihts (fun e' he' => hts e' (List.mem_cons_of_mem _ he'))
            obtain ⟨⟨a, ha_mem, ha_sub⟩, hew⟩ := hts e List.mem_cons_self
            have haw : a.width ≤ (w + 1) * ℓ :=
              (Clause.width_le_width ha_sub).trans
                (hew.trans (Nat.mul_le_mul_right ℓ (Nat.le_succ w)))
            refine ⟨a :: ext, hex_p.mem ha_mem, by simp; omega, fun c hc => ?_, ?_⟩
            · rcases List.mem_cons.1 hc with rfl | hc
              · exact haw
              · exact hex_w c hc
            · intro e' he'
              rcases List.mem_cons.1 he' with rfl | he'
              · exact ⟨a, List.mem_cons_self, ha_sub⟩
              · obtain ⟨d, hd, hds⟩ := hex_cov e' he'
                exact ⟨d, List.mem_cons_of_mem _ hd, hds⟩
        have hts_ax : ∀ e ∈ clauseLift (p.clause idx).dedup g,
            (∃ a ∈ cnfLift φ g, ∀ l ∈ a, l ∈ e) ∧ e.width ≤ w * ℓ := by
          intro e he
          refine ⟨?_, htarg_w e he⟩
          obtain ⟨a, ha, hasub⟩ := clauseLift_dedup_subset (p.clause idx) g he
          exact ⟨a, List.mem_flatMap.2 ⟨p.clause idx, hv, ha⟩, hasub⟩
        obtain ⟨ext, hex_p, hex_len, hex_w, hex_cov⟩ :=
          hstep (clauseLift (p.clause idx).dedup g) hts_ax
        have hB : 2 ^ (w * ℓ) ≤ B :=
          Nat.pow_le_pow_right (by decide) (by rw [Nat.succ_mul]; omega)
        refine ⟨ext ++ ls, hex_p, ?_, ?_, ?_⟩
        · rw [List.length_append, Nat.succ_mul, Nat.add_comm (k * B) B]
          exact Nat.add_le_add (hex_len.trans (htarg_len.trans hB)) hlen
        · intro c hc
          rcases List.mem_append.1 hc with hc | hc
          · exact hex_w c hc
          · exact hwd c hc
        · intro i hi e he
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
          · obtain ⟨d, hd, hds⟩ := hcov i hlt e he
            exact ⟨d, List.mem_append_right _ hd, hds⟩
          · have hieq : i = idx := Fin.ext heq
            subst hieq
            exact hex_cov e he
      | some trip =>
        rcases trip with ⟨i₁, i₂, v⟩
        rw [hpar] at hv
        rcases hv with ⟨hi₁, hi₂, hpv₁, hpv₂, hres⟩
        have hstep : ∀ ts : List (Clause (V × Fin ℓ)),
            (∀ e ∈ ts, e ∈ clauseLift (p.clause idx).dedup g) →
            ∃ ext : List (Clause (V × Fin ℓ)), (cnfLift φ g).IsProof (ext ++ ls) ∧
              ext.length ≤ ts.length * 2 ^ ℓ ∧
              (∀ c ∈ ext, c.width ≤ (w + 1) * ℓ) ∧
              ∀ e ∈ ts, ∃ d ∈ (ext ++ ls), ∀ l ∈ d, l ∈ e := by
          intro ts hts
          induction ts with
          | nil => exact ⟨[], hls, by simp, fun _ h => by simp at h, fun _ h => by simp at h⟩
          | cons e ts ihts =>
            obtain ⟨ext, hex_p, hex_len, hex_w, hex_cov⟩ :=
              ihts (fun e' he' => hts e' (List.mem_cons_of_mem _ he'))
            have he_mem := hts e List.mem_cons_self
            have hew : e.width ≤ w * ℓ := htarg_w e he_mem
            rw [hres, Clause.resolvent] at he_mem
            obtain ⟨e₁, he₁, e₂, he₂, hs₁, hs₂⟩ := clauseLift_split_append _ _ g he_mem
            let base := e₁ ++ e₂
            have hbase_sub : ∀ l ∈ base, l ∈ e := fun l hl => by
              rcases List.mem_append.1 hl with hl | hl
              · exact hs₁ l hl
              · exact hs₂ l hl
            have hbase_w : base.width ≤ w * ℓ :=
              (Clause.width_le_width hbase_sub).trans hew
            have hleaves : ∀ u : Fin ℓ → Bool,
                ∃ d ∈ ext ++ ls, ∀ l ∈ d, l ∈ base ∨ l ∈ forbidBlockClause v u := by
              intro u
              cases hgu : g u
              · have hu_lit : forbidBlockClause v u ∈ literalLift (v, true) g := by
                  rw [literalLift, List.mem_map]
                  exact ⟨u, List.mem_filter.2 ⟨mem_allBoolTuples ℓ u, by simp [hgu]⟩, rfl⟩
                obtain ⟨e₁', he₁', he₁'_sub⟩ :=
                  clauseLift_insert_of_mem (p.clause i₁) g hpv₁ hu_lit e₁ he₁
                obtain ⟨d, hd, hds⟩ := hcov i₁ hi₁ e₁' he₁'
                refine ⟨d, List.mem_append_right _ hd, fun l hl => ?_⟩
                rcases he₁'_sub l (hds l hl) with hl₁ | hl_forb
                · exact Or.inl (List.mem_append_left _ hl₁)
                · exact Or.inr hl_forb
              · have hu_lit : forbidBlockClause v u ∈ literalLift (v, false) g := by
                  rw [literalLift, List.mem_map]
                  exact ⟨u, List.mem_filter.2 ⟨mem_allBoolTuples ℓ u, by simp [hgu]⟩, rfl⟩
                obtain ⟨e₂', he₂', he₂'_sub⟩ :=
                  clauseLift_insert_of_mem (p.clause i₂) g hpv₂ hu_lit e₂ he₂
                obtain ⟨d, hd, hds⟩ := hcov i₂ hi₂ e₂' he₂'
                refine ⟨d, List.mem_append_right _ hd, fun l hl => ?_⟩
                rcases he₂'_sub l (hds l hl) with hl₂ | hl_forb
                · exact Or.inl (List.mem_append_right _ hl₂)
                · exact Or.inr hl_forb
            have hw_cur : ∀ c ∈ ext ++ ls, c.width ≤ w * ℓ + ℓ := by
              intro c hc
              have hmul : (w + 1) * ℓ = w * ℓ + ℓ := by rw [Nat.add_mul, one_mul]
              rw [← hmul]
              rcases List.mem_append.1 hc with hc | hc
              · exact hex_w c hc
              · exact hwd c hc
            have empty_pref : (i : Fin ℓ) → i.1 < ℓ - ℓ → Bool := fun i hi => by omega
            obtain ⟨ext_tree, d_out, hproof_tree, hd_out, hsub_out, htree_len, htree_w⟩ :=
              derives_by_block_tree v base (w * ℓ) hbase_w (ext ++ ls) hex_p hw_cur ℓ le_rfl
                hleaves empty_pref
            have hd_out_sub : ∀ l ∈ d_out, l ∈ e := fun l hl => by
              rcases hsub_out l hl with hb | ⟨i, hi, _⟩
              · exact hbase_sub l hb
              · omega
            refine ⟨ext_tree ++ ext, by simpa [List.append_assoc] using hproof_tree, ?_, ?_, ?_⟩
            · rw [List.length_append, List.length_cons, Nat.succ_mul]
              omega
            · intro c hc
              have hmul : (w + 1) * ℓ = w * ℓ + ℓ := by rw [Nat.add_mul, one_mul]
              rcases List.mem_append.1 hc with hc | hc
              · rw [hmul]; exact htree_w c hc
              · exact hex_w c hc
            · intro e' he'
              rcases List.mem_cons.1 he' with rfl | he'
              · exact ⟨d_out, by simpa [List.append_assoc] using hd_out, hd_out_sub⟩
              · obtain ⟨d, hd, hds⟩ := hex_cov e' he'
                exact ⟨d, List.append_assoc ext_tree ext ls ▸ List.mem_append_right _ hd, hds⟩
        obtain ⟨ext, hex_p, hex_len, hex_w, hex_cov⟩ :=
          hstep (clauseLift (p.clause idx).dedup g) (fun _ he => he)
        have hB : 2 ^ (w * ℓ) * 2 ^ ℓ ≤ B := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by rw [Nat.succ_mul]; omega)
        refine ⟨ext ++ ls, hex_p, ?_, ?_, ?_⟩
        · rw [List.length_append, Nat.succ_mul, Nat.add_comm (k * B) B]
          exact Nat.add_le_add (hex_len.trans ((Nat.mul_le_mul_right _ htarg_len).trans hB)) hlen
        · intro c hc
          rcases List.mem_append.1 hc with hc | hc <;> [exact hex_w c hc; exact hwd c hc]
        · intro i hi e he
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
          · obtain ⟨d, hd, hds⟩ := hcov i hlt e he
            exact ⟨d, List.mem_append_right _ hd, hds⟩
          · rw [show i = idx from Fin.ext heq] at he; exact hex_cov e he
  obtain ⟨ls, hls, hlen, hwd, hcov⟩ := hprefix p.size le_rfl
  let lastIdx : Fin p.size := ⟨p.size - 1, Nat.sub_lt hp_pos Nat.zero_lt_one⟩
  have he_nil : ([] : Clause (V × Fin ℓ)) ∈ clauseLift (p.clause lastIdx).dedup g := by
    rw [show p.clause lastIdx = [] from hp_nil]; simp [clauseLift]
  obtain ⟨d, hd, hdnil⟩ := hcov lastIdx (Nat.sub_lt hp_pos Nat.zero_lt_one) [] he_nil
  have hdnil_eq : d = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun _ hl => List.not_mem_nil (hdnil _ hl)
  subst hdnil_eq
  obtain ⟨p', hp'_ref, hp'_size, hp'_w⟩ := ResProof.ofIsProof hls hd
  refine ⟨p', hp'_ref, hp'_size.trans (hlen.trans (Nat.mul_le_mul_right B hp_size)), ?_⟩
  rw [ResProof.width_le_iff]
  have hfold : ∀ (l : List (Clause (V × Fin ℓ))) (init : ℕ),
      init ≤ (w + 1) * ℓ → (∀ c ∈ l, c.width ≤ (w + 1) * ℓ) →
      l.foldl (fun a c => max a c.width) init ≤ (w + 1) * ℓ := by
    intro l init hinit hl
    induction l generalizing init with
    | nil => exact hinit
    | cons x xs ih =>
      simp only [List.foldl_cons]
      exact ih _ (max_le hinit (hl x List.mem_cons_self)) fun y hy =>
        hl y (List.mem_cons_of_mem _ hy)
  exact fun i => (hp'_w i).trans (hfold ls 0 (Nat.zero_le _) hwd)

end LiftedCNF

end Papers.lipics_itcs_2026_81
