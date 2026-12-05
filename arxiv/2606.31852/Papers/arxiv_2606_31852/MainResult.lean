module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajab Aghamov, Andrey Kudinov, Maik Thanh
   Nguyen, and Jakob Piribauer, "On Modal Logics of Full Products of Neighborhood Frames",
   arXiv:2606.31852, https://arxiv.org/abs/2606.31852 (EPTCS 447, 2026, pp. 1-15, DOI:
   https://doi.org/10.4204/EPTCS.447.1). Original paper copyright (c) 2026 Aghamov, Kudinov,
   Nguyen & Piribauer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31852.PseudoInfinite
public import Mathlib.Data.Nat.Pairing

/-!
# Main Axiomatization Theorems for Full Neighborhood Products (`arXiv:2606.31852`)

Construction of the coordinatewise pairing map `prodToTree` ($g : X \times X \to
(\mathbb{N} \times \{0, 1, 2\})^*$), proof that it is a surjective neighborhood bounded morphism
from $N_\omega^r \times_n^+ N_\omega^r$ to $N(T_{\omega, 3}^r)$ and from
$N_\omega^i \times_n^+ N_\omega^i$ to $N(T_{\omega, 3}^i)$, and the main characterization
theorems
$\mathbf{T} \times_n^+ \mathbf{T} = \mathsf{T}_3\mathsf{m}$ and
$\mathbf{D} \times_n^+ \mathbf{D} = \mathsf{D}_3\mathsf{m}$.

## Main declarations

- `MultiModal.pairStep`, `MultiModal.prodToTree`: coordinatewise step encoding $f(a, b)$ using
  `Nat.pair` and the $\star$-deleting map $g(\alpha, \beta)$.
- `MultiModal.prodToTree_surjective`: surjectivity of $g$ onto `List (ℕ × Fin 3)`.
- `MultiModal.prodToTree_image_basicNhdR_prod`, `MultiModal.prodToTree_image_basicNhdI_prod`:
  the image identities $g(U_m(\alpha) \times U_m(\beta)) = R(g(\alpha, \beta))$ for
  $m \ge \max(st(\alpha), st(\beta))$ (together with horizontal and vertical slice versions).
- `MultiModal.isNhdBoundedMorphism_prodToTree_nr`,
  `MultiModal.isNhdBoundedMorphism_prodToTree_ni`: `prodToTree` is a surjective neighborhood
  bounded morphism $N_\omega^r \times_n^+ N_\omega^r \twoheadrightarrow N(T_{\omega, 3}^r)$ and
  $N_\omega^i \times_n^+ N_\omega^i \twoheadrightarrow N(T_{\omega, 3}^i)$.
- `MultiModal.nhdFullProdLogic_T_eq_logicT3m`, `MultiModal.nhdFullProdLogic_D_eq_logicD3m`,
  `MultiModal.main_result`: $\mathbf{T} \times_n^+ \mathbf{T} = \mathsf{T}_3\mathsf{m}$ and
  $\mathbf{D} \times_n^+ \mathbf{D} = \mathsf{D}_3\mathsf{m}$ for every variable type `P` and
  every world universe `w`.

## Source correspondence

- `sections/boundedmorphism.tex` (definitions of $f, g', g$,
  lines 19–40): `MultiModal.pairStep`, `MultiModal.prodToTree`.
- `sections/boundedmorphism.tex` (`\label{lem:boundedmorphism}`,
  lines 42–143): `MultiModal.prodToTree_surjective`,
  `MultiModal.prodToTree_image_basicNhdR_prod`, `MultiModal.prodToTree_image_basicNhdR_left`,
  `MultiModal.prodToTree_image_basicNhdR_right`,
  `MultiModal.isNhdBoundedMorphism_prodToTree_nr`.
- `sections/boundedmorphism.tex` (Theorem for
  $\mathbf{T} \times_n^+ \mathbf{T}$, lines 148–158):
  `MultiModal.nhdFullProdLogic_T_eq_logicT3m`.
- `sections/boundedmorphism.tex` (Lemma and Theorem for
  $\mathbf{D} \times_n^+ \mathbf{D}$, lines 163–227):
  `MultiModal.prodToTree_image_basicNhdI_prod`, `MultiModal.prodToTree_image_basicNhdI_left`,
  `MultiModal.prodToTree_image_basicNhdI_right`,
  `MultiModal.isNhdBoundedMorphism_prodToTree_ni`,
  `MultiModal.nhdFullProdLogic_D_eq_logicD3m`.
- `sections/intro.tex` (Main result theorem, lines 453–458):
  `MultiModal.main_result`.

## Formalization Notes

None.
-/

@[expose] public section

universe v w

namespace MultiModal

section ProdToTreeDef

/-! ### The Map $g : X \times X \to (\mathbb{N} \times \{0, 1, 2\})^*$ -/

/-- Step-level encoding $f : (\mathbb{N} \cup \{\star\}) \times (\mathbb{N} \cup \{\star\}) \to
(\mathbb{N} \times \{0, 1, 2\}) \cup \{\star\}$ using `Nat.pair`. -/
def pairStep : Option ℕ × Option ℕ → Option (ℕ × Fin 3)
  | (none, none) => none
  | (some a, none) => some (a, 1)
  | (none, some b) => some (b, 2)
  | (some a, some b) => some (Nat.pair a b, 0)

@[simp] lemma pairStep_none_none : pairStep (none, none) = none := rfl
@[simp] lemma pairStep_some_none (a : ℕ) : pairStep (some a, none) = some (a, 1) := rfl
@[simp] lemma pairStep_none_some (b : ℕ) : pairStep (none, some b) = some (b, 2) := rfl
@[simp] lemma pairStep_some_some (a b : ℕ) :
    pairStep (some a, some b) = some (Nat.pair a b, 0) := rfl

/-- The coordinatewise $\star$-deleting map $g : X \times X \to
(\mathbb{N} \times \{0, 1, 2\})^*$. -/
noncomputable def prodToTree (p : PseudoInfSeq × PseudoInfSeq) : List (ℕ × Fin 3) :=
  (List.range (max (stabilizeIndex p.1) (stabilizeIndex p.2))).filterMap
    (fun k ↦ pairStep (p.1.seq k, p.2.seq k))

lemma prodToTree_def (p : PseudoInfSeq × PseudoInfSeq) :
    prodToTree p =
      (List.range (max (stabilizeIndex p.1) (stabilizeIndex p.2))).filterMap
        (fun k ↦ pairStep (p.1.seq k, p.2.seq k)) := rfl

private lemma filterMap_range_add_eq_tri {α : Type*} (f : ℕ → Option α) (a b : ℕ)
    (h : ∀ k : ℕ, a ≤ k → f k = none) :
    (List.range (a + b)).filterMap f = (List.range a).filterMap f := by
  rw [List.range_add, List.filterMap_append]
  have hemp : (List.map (a + ·) (List.range b)).filterMap f = [] := by
    rw [List.filterMap_map]
    induction List.range b with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, Function.comp_apply, h (a + x) (Nat.le_add_right a x)]
      exact ih
  rw [hemp, List.append_nil]

/-- `prodToTree (α, β)` equals `(List.range N).filterMap (fun k ↦ pairStep (α.seq k, β.seq k))`
for any `N ≥ max (stabilizeIndex α) (stabilizeIndex β)`. -/
theorem prodToTree_eq_filterMap_range (α β : PseudoInfSeq) {N : ℕ}
    (hN : max (stabilizeIndex α) (stabilizeIndex β) ≤ N) :
    prodToTree (α, β) =
      (List.range N).filterMap (fun k ↦ pairStep (α.seq k, β.seq k)) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hN
  rw [hr, filterMap_range_add_eq_tri _ (max (stabilizeIndex α) (stabilizeIndex β)) r fun k hk ↦ ?_]
  · rfl
  · rw [stabilizeIndex_spec α ((le_max_left _ _).trans hk),
      stabilizeIndex_spec β ((le_max_right _ _).trans hk), pairStep_none_none]

private def preimageLeftSeq (z : List (ℕ × Fin 3)) : PseudoInfSeq where
  seq k := match z[k]? with
    | none => none
    | some (m, i) => match i.val with
      | 0 => some (Nat.unpair m).1
      | 1 => some m
      | _ => none
  eventually_none := ⟨z.length, fun k hk ↦ by simp [List.getElem?_eq_none hk]⟩

private def preimageRightSeq (z : List (ℕ × Fin 3)) : PseudoInfSeq where
  seq k := match z[k]? with
    | none => none
    | some (m, i) => match i.val with
      | 0 => some (Nat.unpair m).2
      | 2 => some m
      | _ => none
  eventually_none := ⟨z.length, fun k hk ↦ by simp [List.getElem?_eq_none hk]⟩

/-- `prodToTree` is surjective onto `List (ℕ × Fin 3)`. -/
theorem prodToTree_surjective : Function.Surjective prodToTree := by
  intro z
  let α := preimageLeftSeq z
  let β := preimageRightSeq z
  refine ⟨(α, β), ?_⟩
  have hstα : stabilizeIndex α ≤ z.length := (stabilizeIndex_le_iff α).mpr fun k hk ↦ by
    dsimp only [α, preimageLeftSeq]
    rw [List.getElem?_eq_none hk]
  have hstβ : stabilizeIndex β ≤ z.length := (stabilizeIndex_le_iff β).mpr fun k hk ↦ by
    dsimp only [β, preimageRightSeq]
    rw [List.getElem?_eq_none hk]
  rw [prodToTree_eq_filterMap_range α β (max_le hstα hstβ)]
  have hsub : ∀ n : ℕ, n ≤ z.length →
      (List.range n).filterMap (fun k ↦ pairStep (α.seq k, β.seq k)) = z.take n := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filterMap_append, ih (Nat.le_of_succ_le hn), List.filterMap_cons]
      have hkt : k < z.length := Nat.lt_of_succ_le hn
      have hget : z[k]? = some z[k] := List.getElem?_eq_getElem hkt
      have hstep : pairStep (α.seq k, β.seq k) = some z[k] := by
        dsimp only [α, β, preimageLeftSeq, preimageRightSeq]
        rw [hget]
        rcases hzk : z[k] with ⟨m, i⟩
        rcases i with ⟨_ | _ | _ | idx, hidx⟩
        · simp [pairStep]
        · simp [pairStep]
        · simp [pairStep]
        · omega
      simp only [hstep, List.filterMap_nil, List.take_succ_eq_append_getElem hkt]
  simpa using hsub z.length le_rfl

/-- `prodToTree` on spliced pairs `(α.patch m g₁ hg₁, β.patch m g₂ hg₂)` when
`max (stabilizeIndex α) (stabilizeIndex β) ≤ m`. -/
theorem prodToTree_patch (α β : PseudoInfSeq) {m r : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m)
    (g₁ g₂ : ℕ → Option ℕ) (hg₁ : ∀ k : ℕ, r ≤ k → g₁ k = none)
    (hg₂ : ∀ k : ℕ, r ≤ k → g₂ k = none) :
    prodToTree (α.patch m g₁ ⟨r, hg₁⟩, β.patch m g₂ ⟨r, hg₂⟩) =
      prodToTree (α, β) ++ (List.range r).filterMap (fun k ↦ pairStep (g₁ k, g₂ k)) := by
  let ζ := α.patch m g₁ ⟨r, hg₁⟩
  let υ := β.patch m g₂ ⟨r, hg₂⟩
  have hstζ : stabilizeIndex ζ ≤ m + 1 + r := (stabilizeIndex_le_iff ζ).mpr fun k hk ↦ by
    have hm_lt : m < k := by omega
    rw [PseudoInfSeq.patch_seq_of_gt α m g₁ ⟨r, hg₁⟩ hm_lt]
    exact hg₁ (k - (m + 1)) (by omega)
  have hstυ : stabilizeIndex υ ≤ m + 1 + r := (stabilizeIndex_le_iff υ).mpr fun k hk ↦ by
    have hm_lt : m < k := by omega
    rw [PseudoInfSeq.patch_seq_of_gt β m g₂ ⟨r, hg₂⟩ hm_lt]
    exact hg₂ (k - (m + 1)) (by omega)
  rw [prodToTree_eq_filterMap_range ζ υ (max_le hstζ hstυ), List.range_add, List.filterMap_append]
  have hleft : (List.range (m + 1)).filterMap (fun k ↦ pairStep (ζ.seq k, υ.seq k)) =
      prodToTree (α, β) := by
    rw [prodToTree_eq_filterMap_range α β (hm.trans (Nat.le_succ m))]
    refine List.filterMap_congr fun k hk ↦ ?_
    have hle : k ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    dsimp only [ζ, υ]
    rw [PseudoInfSeq.patch_seq_of_le α m g₁ ⟨r, hg₁⟩ hle,
      PseudoInfSeq.patch_seq_of_le β m g₂ ⟨r, hg₂⟩ hle]
  have hright : ((List.range r).map (m + 1 + ·)).filterMap (fun k ↦ pairStep (ζ.seq k, υ.seq k)) =
      (List.range r).filterMap (fun k ↦ pairStep (g₁ k, g₂ k)) := by
    rw [List.filterMap_map]
    refine List.filterMap_congr fun k _ ↦ ?_
    have hm_lt : m < m + 1 + k := by omega
    dsimp only [Function.comp_apply, ζ, υ]
    rw [PseudoInfSeq.patch_seq_of_gt α m g₁ ⟨r, hg₁⟩ hm_lt,
      PseudoInfSeq.patch_seq_of_gt β m g₂ ⟨r, hg₂⟩ hm_lt, Nat.add_sub_cancel_left]
  rw [hleft, hright]

private lemma filterMap_range_eq_nil_of_forall_none {γ : Type*} (f : ℕ → Option γ) {n : ℕ}
    (h : ∀ i < n, f i = none) : (List.range n).filterMap f = [] := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filterMap_append, ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]
    simp [h k (Nat.lt_succ_self k)]

private lemma filterMap_range_eq_singleton_of_unique {γ : Type*} (f : ℕ → Option γ) {n j : ℕ}
    {x : γ} (hj : j < n) (hx : f j = some x) (hnone : ∀ i < n, i ≠ j → f i = none) :
    (List.range n).filterMap f = [x] := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    rw [List.range_succ, List.filterMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have hfk : f k = none := hnone k (Nat.lt_succ_self k) (Nat.ne_of_gt hlt)
      rw [ih hlt fun i hi hne ↦ hnone i (Nat.lt_succ_of_lt hi) hne]
      simp [hfk]
    · have hpre := filterMap_range_eq_nil_of_forall_none f fun i hi ↦
        hnone i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)
      rw [hpre]
      simp [hx]

private lemma filterMap_range_eq_pair_of_two {γ : Type*} (f : ℕ → Option γ) {n j₁ j₂ : ℕ}
    {x y : γ} (hj₁₂ : j₁ < j₂) (hj₂ : j₂ < n) (hx : f j₁ = some x) (hy : f j₂ = some y)
    (hnone : ∀ i < n, i ≠ j₁ → i ≠ j₂ → f i = none) :
    (List.range n).filterMap f = [x, y] := by
  induction n with
  | zero => exact absurd hj₂ (Nat.not_lt_zero _)
  | succ k ih =>
    rw [List.range_succ, List.filterMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with hlt | rfl
    · have hfk : f k = none := hnone k (Nat.lt_succ_self k)
        (Nat.ne_of_gt (hj₁₂.trans hlt)) (Nat.ne_of_gt hlt)
      rw [ih hlt fun i hi h1 h2 ↦ hnone i (Nat.lt_succ_of_lt hi) h1 h2]
      simp [hfk]
    · have hpre := filterMap_range_eq_singleton_of_unique f hj₁₂ hx
        fun i hi hne ↦ hnone i (Nat.lt_succ_of_lt hi) hne (Nat.ne_of_lt hi)
      rw [hpre]
      simp [hy]

private lemma prodToTree_eq_append_tail {α β ζ υ : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m)
    (hζ : ∀ i ≤ m, ζ.seq i = α.seq i) (hυ : ∀ i ≤ m, υ.seq i = β.seq i) :
    ∃ N : ℕ, m + 1 ≤ N ∧ stabilizeIndex ζ ≤ N ∧ stabilizeIndex υ ≤ N ∧
      prodToTree (ζ, υ) = prodToTree (α, β) ++
        (List.range (N - (m + 1))).filterMap
          (fun r ↦ pairStep (ζ.seq (m + 1 + r), υ.seq (m + 1 + r))) := by
  let N := max (m + 1) (max (stabilizeIndex ζ) (stabilizeIndex υ))
  have hm1 : m + 1 ≤ N := le_max_left _ _
  have hstζ : stabilizeIndex ζ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hstυ : stabilizeIndex υ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨N, hm1, hstζ, hstυ, ?_⟩
  have hN : N = (m + 1) + (N - (m + 1)) := (Nat.add_sub_cancel' hm1).symm
  rw [prodToTree_eq_filterMap_range ζ υ (max_le hstζ hstυ)]
  conv_lhs => rw [hN, List.range_add, List.filterMap_append]
  have hleft : (List.range (m + 1)).filterMap (fun k ↦ pairStep (ζ.seq k, υ.seq k)) =
      prodToTree (α, β) := by
    rw [prodToTree_eq_filterMap_range α β (hm.trans (Nat.le_succ m))]
    refine List.filterMap_congr fun k hk ↦ ?_
    have hle : k ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    rw [hζ k hle, hυ k hle]
  rw [hleft, List.filterMap_map]
  rfl

end ProdToTreeDef

section ImageClaims

/-! ### Image Identities on Basic Neighborhoods -/

private lemma prodToTree_mem_treeTsc_rel_zero_of_mem {α β ζ υ : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m)
    (hζ : ζ ∈ basicNhdR α m) (hυ : υ ∈ basicNhdR β m) :
    (prodToTree (α, β), prodToTree (ζ, υ)) ∈ treeTsc.rel 0 := by
  have hmα : stabilizeIndex α ≤ m := (le_max_left _ _).trans hm
  have hmβ : stabilizeIndex β ≤ m := (le_max_right _ _).trans hm
  have hagrζ : ∀ i ≤ m, ζ.seq i = α.seq i := fun i hi ↦
    (mem_basicNhdR_iff.mp hζ).2 i ((max_eq_left hmα).symm ▸ hi)
  have hagrυ : ∀ i ≤ m, υ.seq i = β.seq i := fun i hi ↦
    (mem_basicNhdR_iff.mp hυ).2 i ((max_eq_left hmβ).symm ▸ hi)
  obtain ⟨N, _, hstζ, hstυ, hsplit⟩ := prodToTree_eq_append_tail hm hagrζ hagrυ
  rw [hsplit, mem_treeTsc_rel_zero_iff]
  set tail := (List.range (N - (m + 1))).filterMap
    (fun r ↦ pairStep (ζ.seq (m + 1 + r), υ.seq (m + 1 + r)))
  rcases eq_or_exists_unique_of_mem_basicNhdR hmα hζ with hζeq | ⟨j, hmj, d, hζj, hζrest, _⟩
  · rcases eq_or_exists_unique_of_mem_basicNhdR hmβ hυ with hυeq | ⟨l, hml, e, hυl, hυrest, _⟩
    · have htail : tail = [] := filterMap_range_eq_nil_of_forall_none _ fun r _ ↦ by
        rw [hζeq, hυeq, stabilizeIndex_spec α (by omega), stabilizeIndex_spec β (by omega),
          pairStep_none_none]
      left; simp [htail]
    · have hlN : l < N := lt_stabilizeIndex_of_eq_some υ hυl |>.trans_le hstυ
      have htail : tail = [(e, 2)] := filterMap_range_eq_singleton_of_unique _
        (j := l - (m + 1)) (by omega)
        (by rw [show m + 1 + (l - (m + 1)) = l from by omega, hζeq,
          stabilizeIndex_spec α (by omega), hυl, pairStep_none_some])
        fun r _ hne ↦ by
          rw [hζeq, stabilizeIndex_spec α (by omega), hυrest (m + 1 + r) (by omega) (by omega),
            pairStep_none_none]
      right; right; right; left; exact ⟨e, by simp [htail]⟩
  · rcases eq_or_exists_unique_of_mem_basicNhdR hmβ hυ with hυeq | ⟨l, hml, e, hυl, hυrest, _⟩
    · have hjN : j < N := lt_stabilizeIndex_of_eq_some ζ hζj |>.trans_le hstζ
      have htail : tail = [(d, 1)] := filterMap_range_eq_singleton_of_unique _
        (j := j - (m + 1)) (by omega)
        (by rw [show m + 1 + (j - (m + 1)) = j from by omega, hυeq,
          hζj, stabilizeIndex_spec β (by omega), pairStep_some_none])
        fun r _ hne ↦ by
          rw [hυeq, hζrest (m + 1 + r) (by omega) (by omega), stabilizeIndex_spec β (by omega),
            pairStep_none_none]
      right; right; left; exact ⟨d, by simp [htail]⟩
    · have hjN : j < N := lt_stabilizeIndex_of_eq_some ζ hζj |>.trans_le hstζ
      have hlN : l < N := lt_stabilizeIndex_of_eq_some υ hυl |>.trans_le hstυ
      rcases lt_trichotomy j l with hjl | rfl | hlj
      · have htail : tail = [(d, 1), (e, 2)] := filterMap_range_eq_pair_of_two _
          (j₁ := j - (m + 1)) (j₂ := l - (m + 1)) (by omega) (by omega)
          (by rw [show m + 1 + (j - (m + 1)) = j from by omega,
            hζj, hυrest j hmj (Nat.ne_of_lt hjl), pairStep_some_none])
          (by rw [show m + 1 + (l - (m + 1)) = l from by omega,
            hζrest l hml (Nat.ne_of_gt hjl), hυl, pairStep_none_some])
          fun r _ h1 h2 ↦ by
            rw [hζrest (m + 1 + r) (by omega) (by omega),
              hυrest (m + 1 + r) (by omega) (by omega), pairStep_none_none]
        right; right; right; right; left; exact ⟨d, e, by simp [htail]⟩
      · have htail : tail = [(Nat.pair d e, 0)] := filterMap_range_eq_singleton_of_unique _
          (j := j - (m + 1)) (by omega)
          (by rw [show m + 1 + (j - (m + 1)) = j from by omega,
            hζj, hυl, pairStep_some_some])
          fun r _ hne ↦ by
            rw [hζrest (m + 1 + r) (by omega) (by omega),
              hυrest (m + 1 + r) (by omega) (by omega), pairStep_none_none]
        right; left; exact ⟨Nat.pair d e, by simp [htail]⟩
      · have htail : tail = [(e, 2), (d, 1)] := filterMap_range_eq_pair_of_two _
          (j₁ := l - (m + 1)) (j₂ := j - (m + 1)) (by omega) (by omega)
          (by rw [show m + 1 + (l - (m + 1)) = l from by omega,
            hζrest l hml (Nat.ne_of_lt hlj), hυl, pairStep_none_some])
          (by rw [show m + 1 + (j - (m + 1)) = j from by omega,
            hζj, hυrest j hmj (Nat.ne_of_gt hlj), pairStep_some_none])
          fun r _ h1 h2 ↦ by
            rw [hζrest (m + 1 + r) (by omega) (by omega),
              hυrest (m + 1 + r) (by omega) (by omega), pairStep_none_none]
        right; right; right; right; right; exact ⟨e, d, by simp [htail]⟩

private lemma prodToTree_mem_treeTim_rel_zero_of_mem {α β ζ υ : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m)
    (hζ : ζ ∈ basicNhdI α m) (hυ : υ ∈ basicNhdI β m) :
    (prodToTree (α, β), prodToTree (ζ, υ)) ∈ treeTim.rel 0 := by
  have hmα : stabilizeIndex α ≤ m := (le_max_left _ _).trans hm
  have hmβ : stabilizeIndex β ≤ m := (le_max_right _ _).trans hm
  have hagrζ : ∀ i ≤ m, ζ.seq i = α.seq i := fun i hi ↦
    (mem_basicNhdI_iff.mp hζ).2 i ((max_eq_left hmα).symm ▸ hi)
  have hagrυ : ∀ i ≤ m, υ.seq i = β.seq i := fun i hi ↦
    (mem_basicNhdI_iff.mp hυ).2 i ((max_eq_left hmβ).symm ▸ hi)
  obtain ⟨N, _, hstζ, hstυ, hsplit⟩ := prodToTree_eq_append_tail hm hagrζ hagrυ
  rw [hsplit, mem_treeTim_rel_zero_iff]
  set tail := (List.range (N - (m + 1))).filterMap
    (fun r ↦ pairStep (ζ.seq (m + 1 + r), υ.seq (m + 1 + r)))
  obtain ⟨j, hmj, d, hζj, hζrest, _⟩ := exists_unique_of_mem_basicNhdI hmα hζ
  obtain ⟨l, hml, e, hυl, hυrest, _⟩ := exists_unique_of_mem_basicNhdI hmβ hυ
  have hjN : j < N := lt_stabilizeIndex_of_eq_some ζ hζj |>.trans_le hstζ
  have hlN : l < N := lt_stabilizeIndex_of_eq_some υ hυl |>.trans_le hstυ
  rcases lt_trichotomy j l with hjl | rfl | hlj
  · have htail : tail = [(d, 1), (e, 2)] := filterMap_range_eq_pair_of_two _
      (j₁ := j - (m + 1)) (j₂ := l - (m + 1)) (by omega) (by omega)
      (by rw [show m + 1 + (j - (m + 1)) = j from by omega,
        hζj, hυrest j hmj (Nat.ne_of_lt hjl), pairStep_some_none])
      (by rw [show m + 1 + (l - (m + 1)) = l from by omega,
        hζrest l hml (Nat.ne_of_gt hjl), hυl, pairStep_none_some])
      fun r _ h1 h2 ↦ by
        rw [hζrest (m + 1 + r) (by omega) (by omega),
          hυrest (m + 1 + r) (by omega) (by omega), pairStep_none_none]
    right; left; exact ⟨d, e, by simp [htail]⟩
  · have htail : tail = [(Nat.pair d e, 0)] := filterMap_range_eq_singleton_of_unique _
      (j := j - (m + 1)) (by omega)
      (by rw [show m + 1 + (j - (m + 1)) = j from by omega,
        hζj, hυl, pairStep_some_some])
      fun r _ hne ↦ by
        rw [hζrest (m + 1 + r) (by omega) (by omega),
          hυrest (m + 1 + r) (by omega) (by omega), pairStep_none_none]
    left; exact ⟨Nat.pair d e, by simp [htail]⟩
  · have htail : tail = [(e, 2), (d, 1)] := filterMap_range_eq_pair_of_two _
      (j₁ := l - (m + 1)) (j₂ := j - (m + 1)) (by omega) (by omega)
      (by rw [show m + 1 + (l - (m + 1)) = l from by omega,
        hζrest l hml (Nat.ne_of_lt hlj), hυl, pairStep_none_some])
      (by rw [show m + 1 + (j - (m + 1)) = j from by omega,
        hζj, hυrest j hmj (Nat.ne_of_gt hlj), pairStep_some_none])
      fun r _ h1 h2 ↦ by
        rw [hζrest (m + 1 + r) (by omega) (by omega),
          hυrest (m + 1 + r) (by omega) (by omega), pairStep_none_none]
    right; right; exact ⟨e, d, by simp [htail]⟩

private lemma exists_basicNhdI_pair_single {α β : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m) (c : ℕ) :
    ∃ ζ ∈ basicNhdI α m, ∃ υ ∈ basicNhdI β m,
      prodToTree (ζ, υ) = prodToTree (α, β) ++ [(c, 0)] := by
  let a := (Nat.unpair c).1
  let b := (Nat.unpair c).2
  let g₁ : ℕ → Option ℕ := fun j ↦ if j = 0 then some a else none
  let g₂ : ℕ → Option ℕ := fun j ↦ if j = 0 then some b else none
  have hg₁ : ∀ j : ℕ, 1 ≤ j → g₁ j = none := fun j hj ↦ by simp [g₁, Nat.ne_of_gt hj]
  have hg₂ : ∀ j : ℕ, 1 ≤ j → g₂ j = none := fun j hj ↦ by simp [g₂, Nat.ne_of_gt hj]
  have hmα : stabilizeIndex α ≤ m := (le_max_left _ _).trans hm
  have hmβ : stabilizeIndex β ≤ m := (le_max_right _ _).trans hm
  refine ⟨α.patch m g₁ ⟨1, hg₁⟩, ⟨⟨a, ?_⟩, fun i hi ↦ ?_⟩,
    β.patch m g₂ ⟨1, hg₂⟩, ⟨⟨b, ?_⟩, fun i hi ↦ ?_⟩, ?_⟩
  · rw [forget_patch α hmα g₁ hg₁]; simp [g₁]
  · exact PseudoInfSeq.patch_seq_of_le α m g₁ ⟨1, hg₁⟩ (by rwa [max_eq_left hmα] at hi)
  · rw [forget_patch β hmβ g₂ hg₂]; simp [g₂]
  · exact PseudoInfSeq.patch_seq_of_le β m g₂ ⟨1, hg₂⟩ (by rwa [max_eq_left hmβ] at hi)
  · rw [prodToTree_patch α β hm g₁ g₂ hg₁ hg₂]
    simp [g₁, g₂, a, b]

private lemma exists_basicNhdI_pair_one_two {α β : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m) (c₁ c₂ : ℕ) :
    ∃ ζ ∈ basicNhdI α m, ∃ υ ∈ basicNhdI β m,
      prodToTree (ζ, υ) = prodToTree (α, β) ++ [(c₁, 1), (c₂, 2)] := by
  let g₁ : ℕ → Option ℕ := fun j ↦ if j = 0 then some c₁ else none
  let g₂ : ℕ → Option ℕ := fun j ↦ if j = 1 then some c₂ else none
  have hg₁ : ∀ j : ℕ, 2 ≤ j → g₁ j = none := fun j hj ↦ by
    have hne : j ≠ 0 := by omega
    simp [g₁, hne]
  have hg₂ : ∀ j : ℕ, 2 ≤ j → g₂ j = none := fun j hj ↦ by
    have hne : j ≠ 1 := by omega
    simp [g₂, hne]
  have hmα : stabilizeIndex α ≤ m := (le_max_left _ _).trans hm
  have hmβ : stabilizeIndex β ≤ m := (le_max_right _ _).trans hm
  have hr2 : List.range 2 = [0, 1] := rfl
  refine ⟨α.patch m g₁ ⟨2, hg₁⟩, ⟨⟨c₁, ?_⟩, fun i hi ↦ ?_⟩,
    β.patch m g₂ ⟨2, hg₂⟩, ⟨⟨c₂, ?_⟩, fun i hi ↦ ?_⟩, ?_⟩
  · rw [forget_patch α hmα g₁ hg₁, hr2]; simp [g₁]
  · exact PseudoInfSeq.patch_seq_of_le α m g₁ ⟨2, hg₁⟩ (by rwa [max_eq_left hmα] at hi)
  · rw [forget_patch β hmβ g₂ hg₂, hr2]; simp [g₂]
  · exact PseudoInfSeq.patch_seq_of_le β m g₂ ⟨2, hg₂⟩ (by rwa [max_eq_left hmβ] at hi)
  · rw [prodToTree_patch α β hm g₁ g₂ hg₁ hg₂, hr2]
    simp [g₁, g₂]

private lemma exists_basicNhdI_pair_two_one {α β : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m) (c₁ c₂ : ℕ) :
    ∃ ζ ∈ basicNhdI α m, ∃ υ ∈ basicNhdI β m,
      prodToTree (ζ, υ) = prodToTree (α, β) ++ [(c₁, 2), (c₂, 1)] := by
  let g₁ : ℕ → Option ℕ := fun j ↦ if j = 1 then some c₂ else none
  let g₂ : ℕ → Option ℕ := fun j ↦ if j = 0 then some c₁ else none
  have hg₁ : ∀ j : ℕ, 2 ≤ j → g₁ j = none := fun j hj ↦ by
    have hne : j ≠ 1 := by omega
    simp [g₁, hne]
  have hg₂ : ∀ j : ℕ, 2 ≤ j → g₂ j = none := fun j hj ↦ by
    have hne : j ≠ 0 := by omega
    simp [g₂, hne]
  have hmα : stabilizeIndex α ≤ m := (le_max_left _ _).trans hm
  have hmβ : stabilizeIndex β ≤ m := (le_max_right _ _).trans hm
  have hr2 : List.range 2 = [0, 1] := rfl
  refine ⟨α.patch m g₁ ⟨2, hg₁⟩, ⟨⟨c₂, ?_⟩, fun i hi ↦ ?_⟩,
    β.patch m g₂ ⟨2, hg₂⟩, ⟨⟨c₁, ?_⟩, fun i hi ↦ ?_⟩, ?_⟩
  · rw [forget_patch α hmα g₁ hg₁, hr2]; simp [g₁]
  · exact PseudoInfSeq.patch_seq_of_le α m g₁ ⟨2, hg₁⟩ (by rwa [max_eq_left hmα] at hi)
  · rw [forget_patch β hmβ g₂ hg₂, hr2]; simp [g₂]
  · exact PseudoInfSeq.patch_seq_of_le β m g₂ ⟨2, hg₂⟩ (by rwa [max_eq_left hmβ] at hi)
  · rw [prodToTree_patch α β hm g₁ g₂ hg₁ hg₂, hr2]
    simp [g₁, g₂]

private lemma exists_basicNhdI_left_step {α β : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m) (c : ℕ) :
    ∃ ζ ∈ basicNhdI α m, prodToTree (ζ, β) = prodToTree (α, β) ++ [(c, 1)] := by
  let g₁ : ℕ → Option ℕ := fun j ↦ if j = 0 then some c else none
  let g₂ : ℕ → Option ℕ := fun _ ↦ none
  have hg₁ : ∀ j : ℕ, 1 ≤ j → g₁ j = none := fun j hj ↦ by
    have hne : j ≠ 0 := by omega
    simp [g₁, hne]
  have hg₂ : ∀ j : ℕ, 1 ≤ j → g₂ j = none := fun _ _ ↦ rfl
  have hmα : stabilizeIndex α ≤ m := (le_max_left _ _).trans hm
  have hmβ : stabilizeIndex β ≤ m := (le_max_right _ _).trans hm
  have hβeq : β.patch m g₂ ⟨1, hg₂⟩ = β := PseudoInfSeq.ext (funext fun k ↦ by
    by_cases hk : k ≤ m
    · exact PseudoInfSeq.patch_seq_of_le β m g₂ ⟨1, hg₂⟩ hk
    · rw [PseudoInfSeq.patch_seq_of_gt β m g₂ ⟨1, hg₂⟩ (Nat.lt_of_not_le hk),
        stabilizeIndex_spec β (hmβ.trans (by omega))])
  refine ⟨α.patch m g₁ ⟨1, hg₁⟩, ⟨⟨c, ?_⟩, fun i hi ↦ ?_⟩, ?_⟩
  · rw [forget_patch α hmα g₁ hg₁]; simp [g₁]
  · exact PseudoInfSeq.patch_seq_of_le α m g₁ ⟨1, hg₁⟩ (by rwa [max_eq_left hmα] at hi)
  · conv_lhs => rw [← hβeq]
    rw [prodToTree_patch α β hm g₁ g₂ hg₁ hg₂]
    simp [g₁, g₂]

private lemma exists_basicNhdI_right_step {α β : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m) (c : ℕ) :
    ∃ υ ∈ basicNhdI β m, prodToTree (α, υ) = prodToTree (α, β) ++ [(c, 2)] := by
  let g₁ : ℕ → Option ℕ := fun _ ↦ none
  let g₂ : ℕ → Option ℕ := fun j ↦ if j = 0 then some c else none
  have hg₁ : ∀ j : ℕ, 1 ≤ j → g₁ j = none := fun _ _ ↦ rfl
  have hg₂ : ∀ j : ℕ, 1 ≤ j → g₂ j = none := fun j hj ↦ by
    have hne : j ≠ 0 := by omega
    simp [g₂, hne]
  have hmα : stabilizeIndex α ≤ m := (le_max_left _ _).trans hm
  have hmβ : stabilizeIndex β ≤ m := (le_max_right _ _).trans hm
  have hαeq : α.patch m g₁ ⟨1, hg₁⟩ = α := PseudoInfSeq.ext (funext fun k ↦ by
    by_cases hk : k ≤ m
    · exact PseudoInfSeq.patch_seq_of_le α m g₁ ⟨1, hg₁⟩ hk
    · rw [PseudoInfSeq.patch_seq_of_gt α m g₁ ⟨1, hg₁⟩ (Nat.lt_of_not_le hk),
        stabilizeIndex_spec α (hmα.trans (by omega))])
  refine ⟨β.patch m g₂ ⟨1, hg₂⟩, ⟨⟨c, ?_⟩, fun i hi ↦ ?_⟩, ?_⟩
  · rw [forget_patch β hmβ g₂ hg₂]; simp [g₂]
  · exact PseudoInfSeq.patch_seq_of_le β m g₂ ⟨1, hg₂⟩ (by rwa [max_eq_left hmβ] at hi)
  · conv_lhs => rw [← hαeq]
    rw [prodToTree_patch α β hm g₁ g₂ hg₁ hg₂]
    simp [g₁, g₂]

/-- Product image identity for $N_\omega^r$:
$g(U_m^r(\alpha) \times U_m^r(\beta)) = R_0(g(\alpha, \beta))$ whenever
$m \ge \max(st(\alpha), st(\beta))$. -/
theorem prodToTree_image_basicNhdR_prod {α β : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m) :
    prodToTree '' (basicNhdR α m ×ˢ basicNhdR β m) =
      {w : List (ℕ × Fin 3) | (prodToTree (α, β), w) ∈ treeTsc.rel 0} := by
  ext w
  simp only [Set.mem_image, Set.mem_prod, Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, υ, ⟨hζ, hυ⟩, rfl⟩
    exact prodToTree_mem_treeTsc_rel_zero_of_mem hm hζ hυ
  · intro hw
    rw [mem_treeTsc_rel_zero_iff] at hw
    rcases hw with rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c₁, c₂, rfl⟩ | ⟨c₁, c₂, rfl⟩
    · exact ⟨α, β, ⟨self_mem_basicNhdR α m, self_mem_basicNhdR β m⟩, rfl⟩
    · obtain ⟨ζ, hζ, υ, hυ, hprod⟩ := exists_basicNhdI_pair_single hm c
      exact ⟨ζ, υ, ⟨basicNhdI_subset_basicNhdR α m hζ, basicNhdI_subset_basicNhdR β m hυ⟩, hprod⟩
    · obtain ⟨ζ, hζ, hprod⟩ := exists_basicNhdI_left_step hm c
      exact ⟨ζ, β, ⟨basicNhdI_subset_basicNhdR α m hζ, self_mem_basicNhdR β m⟩, hprod⟩
    · obtain ⟨υ, hυ, hprod⟩ := exists_basicNhdI_right_step hm c
      exact ⟨α, υ, ⟨self_mem_basicNhdR α m, basicNhdI_subset_basicNhdR β m hυ⟩, hprod⟩
    · obtain ⟨ζ, hζ, υ, hυ, hprod⟩ := exists_basicNhdI_pair_one_two hm c₁ c₂
      exact ⟨ζ, υ, ⟨basicNhdI_subset_basicNhdR α m hζ, basicNhdI_subset_basicNhdR β m hυ⟩, hprod⟩
    · obtain ⟨ζ, hζ, υ, hυ, hprod⟩ := exists_basicNhdI_pair_two_one hm c₁ c₂
      exact ⟨ζ, υ, ⟨basicNhdI_subset_basicNhdR α m hζ, basicNhdI_subset_basicNhdR β m hυ⟩, hprod⟩

/-- Horizontal slice image identity for $N_\omega^r$:
$g(U_m^r(\alpha) \times \{\beta\}) = R_1(g(\alpha, \beta))$ whenever
$m \ge \max(st(\alpha), st(\beta))$. -/
theorem prodToTree_image_basicNhdR_left {α β : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m) :
    prodToTree '' (basicNhdR α m ×ˢ ({β} : Set PseudoInfSeq)) =
      {w : List (ℕ × Fin 3) | (prodToTree (α, β), w) ∈ treeTsc.rel 1} := by
  ext w
  simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, υ, ⟨hζ, hυeq⟩, rfl⟩
    rw [hυeq]
    have hmα : stabilizeIndex α ≤ m := (le_max_left _ _).trans hm
    have hmβ : stabilizeIndex β ≤ m := (le_max_right _ _).trans hm
    have hagrζ : ∀ i ≤ m, ζ.seq i = α.seq i := fun i hi ↦
      (mem_basicNhdR_iff.mp hζ).2 i ((max_eq_left hmα).symm ▸ hi)
    obtain ⟨N, _, hstζ, _, hsplit⟩ := prodToTree_eq_append_tail hm hagrζ (fun _ _ ↦ rfl)
    rw [hsplit, mem_treeTsc_rel_one_iff]
    set tail := (List.range (N - (m + 1))).filterMap
      (fun r ↦ pairStep (ζ.seq (m + 1 + r), β.seq (m + 1 + r)))
    rcases eq_or_exists_unique_of_mem_basicNhdR hmα hζ with hζeq | ⟨j, _, d, hζj, hζrest, _⟩
    · have htail : tail = [] := filterMap_range_eq_nil_of_forall_none _ fun r _ ↦ by
        rw [hζeq, stabilizeIndex_spec α (by omega), stabilizeIndex_spec β (by omega),
          pairStep_none_none]
      left; simp [htail]
    · have hjN : j < N := lt_stabilizeIndex_of_eq_some ζ hζj |>.trans_le hstζ
      have htail : tail = [(d, 1)] := filterMap_range_eq_singleton_of_unique _
        (j := j - (m + 1)) (by omega)
        (by rw [show m + 1 + (j - (m + 1)) = j from by omega,
          hζj, stabilizeIndex_spec β (by omega), pairStep_some_none])
        fun r _ hne ↦ by
          rw [hζrest (m + 1 + r) (by omega) (by omega), stabilizeIndex_spec β (by omega),
            pairStep_none_none]
      right; exact ⟨d, by simp [htail]⟩
  · intro hw
    rw [mem_treeTsc_rel_one_iff] at hw
    rcases hw with rfl | ⟨c, rfl⟩
    · exact ⟨α, β, ⟨self_mem_basicNhdR α m, rfl⟩, rfl⟩
    · obtain ⟨ζ, hζ, hprod⟩ := exists_basicNhdI_left_step hm c
      exact ⟨ζ, β, ⟨basicNhdI_subset_basicNhdR α m hζ, rfl⟩, hprod⟩

/-- Vertical slice image identity for $N_\omega^r$:
$g(\{\alpha\} \times U_m^r(\beta)) = R_2(g(\alpha, \beta))$ whenever
$m \ge \max(st(\alpha), st(\beta))$. -/
theorem prodToTree_image_basicNhdR_right {α β : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m) :
    prodToTree '' (({α} : Set PseudoInfSeq) ×ˢ basicNhdR β m) =
      {w : List (ℕ × Fin 3) | (prodToTree (α, β), w) ∈ treeTsc.rel 2} := by
  ext w
  simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, υ, ⟨hζeq, hυ⟩, rfl⟩
    rw [hζeq]
    have hmα : stabilizeIndex α ≤ m := (le_max_left _ _).trans hm
    have hmβ : stabilizeIndex β ≤ m := (le_max_right _ _).trans hm
    have hagrυ : ∀ i ≤ m, υ.seq i = β.seq i := fun i hi ↦
      (mem_basicNhdR_iff.mp hυ).2 i ((max_eq_left hmβ).symm ▸ hi)
    obtain ⟨N, _, _, hstυ, hsplit⟩ := prodToTree_eq_append_tail hm (fun _ _ ↦ rfl) hagrυ
    rw [hsplit, mem_treeTsc_rel_two_iff]
    set tail := (List.range (N - (m + 1))).filterMap
      (fun r ↦ pairStep (α.seq (m + 1 + r), υ.seq (m + 1 + r)))
    rcases eq_or_exists_unique_of_mem_basicNhdR hmβ hυ with hυeq | ⟨l, _, e, hυl, hυrest, _⟩
    · have htail : tail = [] := filterMap_range_eq_nil_of_forall_none _ fun r _ ↦ by
        rw [hυeq, stabilizeIndex_spec α (by omega), stabilizeIndex_spec β (by omega),
          pairStep_none_none]
      left; simp [htail]
    · have hlN : l < N := lt_stabilizeIndex_of_eq_some υ hυl |>.trans_le hstυ
      have htail : tail = [(e, 2)] := filterMap_range_eq_singleton_of_unique _
        (j := l - (m + 1)) (by omega)
        (by rw [show m + 1 + (l - (m + 1)) = l from by omega,
          stabilizeIndex_spec α (by omega), hυl, pairStep_none_some])
        fun r _ hne ↦ by
          rw [stabilizeIndex_spec α (by omega), hυrest (m + 1 + r) (by omega) (by omega),
            pairStep_none_none]
      right; exact ⟨e, by simp [htail]⟩
  · intro hw
    rw [mem_treeTsc_rel_two_iff] at hw
    rcases hw with rfl | ⟨c, rfl⟩
    · exact ⟨α, β, ⟨rfl, self_mem_basicNhdR β m⟩, rfl⟩
    · obtain ⟨υ, hυ, hprod⟩ := exists_basicNhdI_right_step hm c
      exact ⟨α, υ, ⟨rfl, basicNhdI_subset_basicNhdR β m hυ⟩, hprod⟩

/-- Product image identity for $N_\omega^i$:
$g(U_m^i(\alpha) \times U_m^i(\beta)) = R'_0(g(\alpha, \beta))$ whenever
$m \ge \max(st(\alpha), st(\beta))$. -/
theorem prodToTree_image_basicNhdI_prod {α β : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m) :
    prodToTree '' (basicNhdI α m ×ˢ basicNhdI β m) =
      {w : List (ℕ × Fin 3) | (prodToTree (α, β), w) ∈ treeTim.rel 0} := by
  ext w
  simp only [Set.mem_image, Set.mem_prod, Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, υ, ⟨hζ, hυ⟩, rfl⟩
    exact prodToTree_mem_treeTim_rel_zero_of_mem hm hζ hυ
  · intro hw
    rw [mem_treeTim_rel_zero_iff] at hw
    rcases hw with ⟨c, rfl⟩ | ⟨c₁, c₂, rfl⟩ | ⟨c₁, c₂, rfl⟩
    · obtain ⟨ζ, hζ, υ, hυ, hprod⟩ := exists_basicNhdI_pair_single hm c
      exact ⟨ζ, υ, ⟨hζ, hυ⟩, hprod⟩
    · obtain ⟨ζ, hζ, υ, hυ, hprod⟩ := exists_basicNhdI_pair_one_two hm c₁ c₂
      exact ⟨ζ, υ, ⟨hζ, hυ⟩, hprod⟩
    · obtain ⟨ζ, hζ, υ, hυ, hprod⟩ := exists_basicNhdI_pair_two_one hm c₁ c₂
      exact ⟨ζ, υ, ⟨hζ, hυ⟩, hprod⟩

/-- Horizontal slice image identity for $N_\omega^i$:
$g(U_m^i(\alpha) \times \{\beta\}) = R'_1(g(\alpha, \beta))$ whenever
$m \ge \max(st(\alpha), st(\beta))$. -/
theorem prodToTree_image_basicNhdI_left {α β : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m) :
    prodToTree '' (basicNhdI α m ×ˢ ({β} : Set PseudoInfSeq)) =
      {w : List (ℕ × Fin 3) | (prodToTree (α, β), w) ∈ treeTim.rel 1} := by
  ext w
  simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, υ, ⟨hζ, hυeq⟩, rfl⟩
    rw [hυeq]
    have hmα : stabilizeIndex α ≤ m := (le_max_left _ _).trans hm
    have hmβ : stabilizeIndex β ≤ m := (le_max_right _ _).trans hm
    have hagrζ : ∀ i ≤ m, ζ.seq i = α.seq i := fun i hi ↦
      (mem_basicNhdI_iff.mp hζ).2 i ((max_eq_left hmα).symm ▸ hi)
    obtain ⟨N, _, hstζ, _, hsplit⟩ := prodToTree_eq_append_tail hm hagrζ (fun _ _ ↦ rfl)
    rw [hsplit, mem_treeTim_rel_one_iff]
    set tail := (List.range (N - (m + 1))).filterMap
      (fun r ↦ pairStep (ζ.seq (m + 1 + r), β.seq (m + 1 + r)))
    obtain ⟨j, _, d, hζj, hζrest, _⟩ := exists_unique_of_mem_basicNhdI hmα hζ
    have hjN : j < N := lt_stabilizeIndex_of_eq_some ζ hζj |>.trans_le hstζ
    have htail : tail = [(d, 1)] := filterMap_range_eq_singleton_of_unique _
      (j := j - (m + 1)) (by omega)
      (by rw [show m + 1 + (j - (m + 1)) = j from by omega,
        hζj, stabilizeIndex_spec β (by omega), pairStep_some_none])
      fun r _ hne ↦ by
        rw [hζrest (m + 1 + r) (by omega) (by omega), stabilizeIndex_spec β (by omega),
          pairStep_none_none]
    exact ⟨d, by simp [htail]⟩
  · intro hw
    rw [mem_treeTim_rel_one_iff] at hw
    rcases hw with ⟨c, rfl⟩
    obtain ⟨ζ, hζ, hprod⟩ := exists_basicNhdI_left_step hm c
    exact ⟨ζ, β, ⟨hζ, rfl⟩, hprod⟩

/-- Vertical slice image identity for $N_\omega^i$:
$g(\{\alpha\} \times U_m^i(\beta)) = R'_2(g(\alpha, \beta))$ whenever
$m \ge \max(st(\alpha), st(\beta))$. -/
theorem prodToTree_image_basicNhdI_right {α β : PseudoInfSeq} {m : ℕ}
    (hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m) :
    prodToTree '' (({α} : Set PseudoInfSeq) ×ˢ basicNhdI β m) =
      {w : List (ℕ × Fin 3) | (prodToTree (α, β), w) ∈ treeTim.rel 2} := by
  ext w
  simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, υ, ⟨hζeq, hυ⟩, rfl⟩
    rw [hζeq]
    have hmα : stabilizeIndex α ≤ m := (le_max_left _ _).trans hm
    have hmβ : stabilizeIndex β ≤ m := (le_max_right _ _).trans hm
    have hagrυ : ∀ i ≤ m, υ.seq i = β.seq i := fun i hi ↦
      (mem_basicNhdI_iff.mp hυ).2 i ((max_eq_left hmβ).symm ▸ hi)
    obtain ⟨N, _, _, hstυ, hsplit⟩ := prodToTree_eq_append_tail hm (fun _ _ ↦ rfl) hagrυ
    rw [hsplit, mem_treeTim_rel_two_iff]
    set tail := (List.range (N - (m + 1))).filterMap
      (fun r ↦ pairStep (α.seq (m + 1 + r), υ.seq (m + 1 + r)))
    obtain ⟨l, _, e, hυl, hυrest, _⟩ := exists_unique_of_mem_basicNhdI hmβ hυ
    have hlN : l < N := lt_stabilizeIndex_of_eq_some υ hυl |>.trans_le hstυ
    have htail : tail = [(e, 2)] := filterMap_range_eq_singleton_of_unique _
      (j := l - (m + 1)) (by omega)
      (by rw [show m + 1 + (l - (m + 1)) = l from by omega,
        stabilizeIndex_spec α (by omega), hυl, pairStep_none_some])
      fun r _ hne ↦ by
        rw [stabilizeIndex_spec α (by omega), hυrest (m + 1 + r) (by omega) (by omega),
          pairStep_none_none]
    exact ⟨e, by simp [htail]⟩
  · intro hw
    rw [mem_treeTim_rel_two_iff] at hw
    rcases hw with ⟨c, rfl⟩
    obtain ⟨υ, hυ, hprod⟩ := exists_basicNhdI_right_step hm c
    exact ⟨α, υ, ⟨rfl, hυ⟩, hprod⟩

end ImageClaims

section BoundedMorphismsAndMainResult

/-! ### Bounded Morphisms and Main Axiomatization Theorems -/

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

/-- `prodToTree` is a neighborhood bounded morphism from `frameNr.fullProd frameNr` to
`treeTsc.toNeighborhood`. -/
theorem isNhdBoundedMorphism_prodToTree_nr :
    IsNhdBoundedMorphism (frameNr.fullProd frameNr).nhds
      treeTsc.toNeighborhood.nhds prodToTree := by
  let Rr : Fin 3 → SetRel (List (ℕ × Fin 3)) (List (ℕ × Fin 3)) :=
    fun i ↦ match i.val with
      | 1 => {p | p.2 = p.1 ∨ ∃ m : ℕ, p.2 = p.1 ++ [(m, 1)]}
      | 2 => {p | p.2 = p.1 ∨ ∃ m : ℕ, p.2 = p.1 ++ [(m, 2)]}
      | _ => {p | p.2 = p.1 ∨ (∃ m : ℕ, p.2 = p.1 ++ [(m, 0)]) ∨
          (∃ m : ℕ, p.2 = p.1 ++ [(m, 1)]) ∨ (∃ m : ℕ, p.2 = p.1 ++ [(m, 2)]) ∨
          (∃ m₁ m₂ : ℕ, p.2 = p.1 ++ [(m₁, 1), (m₂, 2)]) ∨
          (∃ m₁ m₂ : ℕ, p.2 = p.1 ++ [(m₁, 2), (m₂, 1)])}
  let τr : Unit → PseudoInfSeq → Filter PseudoInfSeq := fun _ ↦ nhdFilterR
  change IsNhdBoundedMorphism (nhdFullProdMap τr τr) (kripkeToNhd Rr) prodToTree
  refine ⟨fun i ⟨α, β⟩ U hU ↦ ?_, fun i ⟨α, β⟩ V hV ↦ ?_⟩
  · refine fin3_cases (P := fun j ↦ U ∈ nhdFullProdMap τr τr j (α, β) →
        prodToTree '' U ∈ kripkeToNhd Rr j (prodToTree (α, β))) ?_ ?_ ?_ i hU
    · intro h0
      rw [mem_nhdFullProdMap_zero_iff] at h0
      obtain ⟨A, hA, B, hB, hsub⟩ := h0
      obtain ⟨k₁, hk₁⟩ := mem_nhdFilterR_iff.mp hA
      obtain ⟨k₂, hk₂⟩ := mem_nhdFilterR_iff.mp hB
      let m := max (max k₁ k₂) (max (stabilizeIndex α) (stabilizeIndex β))
      have hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m := le_max_right _ _
      have hrect : basicNhdR α m ×ˢ basicNhdR β m ⊆ U :=
        (Set.prod_mono ((basicNhdR_antitone α ((le_max_left k₁ k₂).trans (le_max_left _ _))).trans
          hk₁) ((basicNhdR_antitone β ((le_max_right k₁ k₂).trans (le_max_left _ _))).trans
          hk₂)).trans hsub
      rw [mem_kripkeToNhd_iff]
      intro w hw
      have hw' : w ∈ {w' : List (ℕ × Fin 3) | (prodToTree (α, β), w') ∈ treeTsc.rel 0} := hw
      rw [← prodToTree_image_basicNhdR_prod hm] at hw'
      exact Set.image_mono hrect hw'
    · intro h1
      rw [mem_nhdFullProdMap_one_iff_exists] at h1
      obtain ⟨A, hA, hsub⟩ := h1
      obtain ⟨k, hk⟩ := mem_nhdFilterR_iff.mp hA
      let m := max k (max (stabilizeIndex α) (stabilizeIndex β))
      have hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m := le_max_right _ _
      have hrect : basicNhdR α m ×ˢ ({β} : Set PseudoInfSeq) ⊆ U :=
        (Set.prod_mono ((basicNhdR_antitone α (le_max_left _ _)).trans hk)
          Set.Subset.rfl).trans hsub
      rw [mem_kripkeToNhd_iff]
      intro w hw
      have hw' : w ∈ {w' : List (ℕ × Fin 3) | (prodToTree (α, β), w') ∈ treeTsc.rel 1} := hw
      rw [← prodToTree_image_basicNhdR_left hm] at hw'
      exact Set.image_mono hrect hw'
    · intro h2
      rw [mem_nhdFullProdMap_two_iff_exists] at h2
      obtain ⟨B, hB, hsub⟩ := h2
      obtain ⟨k, hk⟩ := mem_nhdFilterR_iff.mp hB
      let m := max k (max (stabilizeIndex α) (stabilizeIndex β))
      have hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m := le_max_right _ _
      have hrect : ({α} : Set PseudoInfSeq) ×ˢ basicNhdR β m ⊆ U :=
        (Set.prod_mono Set.Subset.rfl
          ((basicNhdR_antitone β (le_max_left _ _)).trans hk)).trans hsub
      rw [mem_kripkeToNhd_iff]
      intro w hw
      have hw' : w ∈ {w' : List (ℕ × Fin 3) | (prodToTree (α, β), w') ∈ treeTsc.rel 2} := hw
      rw [← prodToTree_image_basicNhdR_right hm] at hw'
      exact Set.image_mono hrect hw'
  · let m := max (stabilizeIndex α) (stabilizeIndex β)
    have hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m := le_rfl
    refine fin3_cases (P := fun j ↦ V ∈ kripkeToNhd Rr j (prodToTree (α, β)) →
        ∃ U ∈ nhdFullProdMap τr τr j (α, β), prodToTree '' U ⊆ V)
      ?_ ?_ ?_ i hV
    · intro h0
      rw [mem_kripkeToNhd_iff] at h0
      refine ⟨basicNhdR α m ×ˢ basicNhdR β m, mem_nhdFullProdMap_zero_iff.mpr
        ⟨basicNhdR α m, mem_nhdFilterR_iff.mpr ⟨m, Set.Subset.rfl⟩,
         basicNhdR β m, mem_nhdFilterR_iff.mpr ⟨m, Set.Subset.rfl⟩, Set.Subset.rfl⟩, ?_⟩
      rw [prodToTree_image_basicNhdR_prod hm]
      exact h0
    · intro h1
      rw [mem_kripkeToNhd_iff] at h1
      refine ⟨basicNhdR α m ×ˢ ({β} : Set PseudoInfSeq), mem_nhdFullProdMap_one_iff_exists.mpr
        ⟨basicNhdR α m, mem_nhdFilterR_iff.mpr ⟨m, Set.Subset.rfl⟩, Set.Subset.rfl⟩, ?_⟩
      rw [prodToTree_image_basicNhdR_left hm]
      exact h1
    · intro h2
      rw [mem_kripkeToNhd_iff] at h2
      refine ⟨({α} : Set PseudoInfSeq) ×ˢ basicNhdR β m, mem_nhdFullProdMap_two_iff_exists.mpr
        ⟨basicNhdR β m, mem_nhdFilterR_iff.mpr ⟨m, Set.Subset.rfl⟩, Set.Subset.rfl⟩, ?_⟩
      rw [prodToTree_image_basicNhdR_right hm]
      exact h2

/-- `prodToTree` is a neighborhood bounded morphism from `frameNi.fullProd frameNi` to
`treeTim.toNeighborhood`. -/
theorem isNhdBoundedMorphism_prodToTree_ni :
    IsNhdBoundedMorphism (frameNi.fullProd frameNi).nhds
      treeTim.toNeighborhood.nhds prodToTree := by
  let Ri : Fin 3 → SetRel (List (ℕ × Fin 3)) (List (ℕ × Fin 3)) :=
    fun i ↦ match i.val with
      | 1 => {p | ∃ m : ℕ, p.2 = p.1 ++ [(m, 1)]}
      | 2 => {p | ∃ m : ℕ, p.2 = p.1 ++ [(m, 2)]}
      | _ => {p | (∃ m : ℕ, p.2 = p.1 ++ [(m, 0)]) ∨
          (∃ m₁ m₂ : ℕ, p.2 = p.1 ++ [(m₁, 1), (m₂, 2)]) ∨
          (∃ m₁ m₂ : ℕ, p.2 = p.1 ++ [(m₁, 2), (m₂, 1)])}
  let τi : Unit → PseudoInfSeq → Filter PseudoInfSeq := fun _ ↦ nhdFilterI
  change IsNhdBoundedMorphism (nhdFullProdMap τi τi) (kripkeToNhd Ri) prodToTree
  refine ⟨fun i ⟨α, β⟩ U hU ↦ ?_, fun i ⟨α, β⟩ V hV ↦ ?_⟩
  · refine fin3_cases (P := fun j ↦ U ∈ nhdFullProdMap τi τi j (α, β) →
        prodToTree '' U ∈ kripkeToNhd Ri j (prodToTree (α, β))) ?_ ?_ ?_ i hU
    · intro h0
      rw [mem_nhdFullProdMap_zero_iff] at h0
      obtain ⟨A, hA, B, hB, hsub⟩ := h0
      obtain ⟨k₁, hk₁⟩ := mem_nhdFilterI_iff.mp hA
      obtain ⟨k₂, hk₂⟩ := mem_nhdFilterI_iff.mp hB
      let m := max (max k₁ k₂) (max (stabilizeIndex α) (stabilizeIndex β))
      have hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m := le_max_right _ _
      have hrect : basicNhdI α m ×ˢ basicNhdI β m ⊆ U :=
        (Set.prod_mono ((basicNhdI_antitone α ((le_max_left k₁ k₂).trans (le_max_left _ _))).trans
          hk₁) ((basicNhdI_antitone β ((le_max_right k₁ k₂).trans (le_max_left _ _))).trans
          hk₂)).trans hsub
      rw [mem_kripkeToNhd_iff]
      intro w hw
      have hw' : w ∈ {w' : List (ℕ × Fin 3) | (prodToTree (α, β), w') ∈ treeTim.rel 0} := hw
      rw [← prodToTree_image_basicNhdI_prod hm] at hw'
      exact Set.image_mono hrect hw'
    · intro h1
      rw [mem_nhdFullProdMap_one_iff_exists] at h1
      obtain ⟨A, hA, hsub⟩ := h1
      obtain ⟨k, hk⟩ := mem_nhdFilterI_iff.mp hA
      let m := max k (max (stabilizeIndex α) (stabilizeIndex β))
      have hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m := le_max_right _ _
      have hrect : basicNhdI α m ×ˢ ({β} : Set PseudoInfSeq) ⊆ U :=
        (Set.prod_mono ((basicNhdI_antitone α (le_max_left _ _)).trans hk)
          Set.Subset.rfl).trans hsub
      rw [mem_kripkeToNhd_iff]
      intro w hw
      have hw' : w ∈ {w' : List (ℕ × Fin 3) | (prodToTree (α, β), w') ∈ treeTim.rel 1} := hw
      rw [← prodToTree_image_basicNhdI_left hm] at hw'
      exact Set.image_mono hrect hw'
    · intro h2
      rw [mem_nhdFullProdMap_two_iff_exists] at h2
      obtain ⟨B, hB, hsub⟩ := h2
      obtain ⟨k, hk⟩ := mem_nhdFilterI_iff.mp hB
      let m := max k (max (stabilizeIndex α) (stabilizeIndex β))
      have hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m := le_max_right _ _
      have hrect : ({α} : Set PseudoInfSeq) ×ˢ basicNhdI β m ⊆ U :=
        (Set.prod_mono Set.Subset.rfl
          ((basicNhdI_antitone β (le_max_left _ _)).trans hk)).trans hsub
      rw [mem_kripkeToNhd_iff]
      intro w hw
      have hw' : w ∈ {w' : List (ℕ × Fin 3) | (prodToTree (α, β), w') ∈ treeTim.rel 2} := hw
      rw [← prodToTree_image_basicNhdI_right hm] at hw'
      exact Set.image_mono hrect hw'
  · let m := max (stabilizeIndex α) (stabilizeIndex β)
    have hm : max (stabilizeIndex α) (stabilizeIndex β) ≤ m := le_rfl
    refine fin3_cases (P := fun j ↦ V ∈ kripkeToNhd Ri j (prodToTree (α, β)) →
        ∃ U ∈ nhdFullProdMap τi τi j (α, β), prodToTree '' U ⊆ V)
      ?_ ?_ ?_ i hV
    · intro h0
      rw [mem_kripkeToNhd_iff] at h0
      refine ⟨basicNhdI α m ×ˢ basicNhdI β m, mem_nhdFullProdMap_zero_iff.mpr
        ⟨basicNhdI α m, mem_nhdFilterI_iff.mpr ⟨m, Set.Subset.rfl⟩,
         basicNhdI β m, mem_nhdFilterI_iff.mpr ⟨m, Set.Subset.rfl⟩, Set.Subset.rfl⟩, ?_⟩
      rw [prodToTree_image_basicNhdI_prod hm]
      exact h0
    · intro h1
      rw [mem_kripkeToNhd_iff] at h1
      refine ⟨basicNhdI α m ×ˢ ({β} : Set PseudoInfSeq), mem_nhdFullProdMap_one_iff_exists.mpr
        ⟨basicNhdI α m, mem_nhdFilterI_iff.mpr ⟨m, Set.Subset.rfl⟩, Set.Subset.rfl⟩, ?_⟩
      rw [prodToTree_image_basicNhdI_left hm]
      exact h1
    · intro h2
      rw [mem_kripkeToNhd_iff] at h2
      refine ⟨({α} : Set PseudoInfSeq) ×ˢ basicNhdI β m, mem_nhdFullProdMap_two_iff_exists.mpr
        ⟨basicNhdI β m, mem_nhdFilterI_iff.mpr ⟨m, Set.Subset.rfl⟩, Set.Subset.rfl⟩, ?_⟩
      rw [prodToTree_image_basicNhdI_right hm]
      exact h2

/-- First main theorem: $\mathbf{T} \times_n^+ \mathbf{T} = \mathsf{T}_3\mathsf{m}$ for every
propositional variable type `P` and every world universe `w`. -/
theorem nhdFullProdLogic_T_eq_logicT3m {P : Type v} :
    nhdFullProdLogic.{v, w} (logicUniT : Set (Formula Unit P)) logicUniT = logicT3m := by
  refine Set.Subset.antisymm ?_ logicT3m_subset_nhdFullProdLogic
  intro φ hφ
  have hmem : frameNr.ulift.{0, 0, w} ∈
      nhdFrameClass.{0, v, w} (logicUniT : Set (Formula Unit P)) :=
    NeighborhoodFrame.ulift_mem_nhdFrameClass_iff.mpr
      (mem_nhdFrameClass_iff.mpr logicUniT_subset_frameNr_logic)
  have hval : φ ∈ ((frameNr.ulift.{0, 0, w}.fullProd frameNr.ulift.{0, 0, w}).logic :
      Set (Formula (Fin 3) P)) :=
    (mem_nhdFullProdLogic_iff.mp hφ) _ hmem _ hmem
  rw [NeighborhoodFrame.fullProd_logic_ulift] at hval
  have hsub : ((frameNr.fullProd frameNr).logic : Set (Formula (Fin 3) P)) ⊆ logicT3m := by
    rw [logicT3m_eq_treeTsc_logic, ← KripkeFrame.logic_toNeighborhood]
    exact isNhdBoundedMorphism_prodToTree_nr.logic_subset_of_surjective prodToTree_surjective
  exact hsub hval

/-- Second main theorem: $\mathbf{D} \times_n^+ \mathbf{D} = \mathsf{D}_3\mathsf{m}$ for every
propositional variable type `P` and every world universe `w`. -/
theorem nhdFullProdLogic_D_eq_logicD3m {P : Type v} :
    nhdFullProdLogic.{v, w} (logicUniD : Set (Formula Unit P)) logicUniD = logicD3m := by
  refine Set.Subset.antisymm ?_ logicD3m_subset_nhdFullProdLogic
  intro φ hφ
  have hmem : frameNi.ulift.{0, 0, w} ∈
      nhdFrameClass.{0, v, w} (logicUniD : Set (Formula Unit P)) :=
    NeighborhoodFrame.ulift_mem_nhdFrameClass_iff.mpr
      (mem_nhdFrameClass_iff.mpr logicUniD_subset_frameNi_logic)
  have hval : φ ∈ ((frameNi.ulift.{0, 0, w}.fullProd frameNi.ulift.{0, 0, w}).logic :
      Set (Formula (Fin 3) P)) :=
    (mem_nhdFullProdLogic_iff.mp hφ) _ hmem _ hmem
  rw [NeighborhoodFrame.fullProd_logic_ulift] at hval
  have hsub : ((frameNi.fullProd frameNi).logic : Set (Formula (Fin 3) P)) ⊆ logicD3m := by
    rw [logicD3m_eq_treeTim_logic, ← KripkeFrame.logic_toNeighborhood]
    exact isNhdBoundedMorphism_prodToTree_ni.logic_subset_of_surjective prodToTree_surjective
  exact hsub hval

/-- Combined main result: $\mathbf{T} \times_n^+ \mathbf{T} = \mathsf{T}_3\mathsf{m}$ and
$\mathbf{D} \times_n^+ \mathbf{D} = \mathsf{D}_3\mathsf{m}$ for every variable type `P` and
every world universe `w`. -/
theorem main_result {P : Type v} :
    nhdFullProdLogic.{v, w} (logicUniT : Set (Formula Unit P)) logicUniT = logicT3m ∧
      nhdFullProdLogic.{v, w} (logicUniD : Set (Formula Unit P)) logicUniD = logicD3m :=
  ⟨nhdFullProdLogic_T_eq_logicT3m, nhdFullProdLogic_D_eq_logicD3m⟩

end BoundedMorphismsAndMainResult

end MultiModal
