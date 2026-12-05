module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dömötör Pálvölgyi, "Note on
   polychromatic coloring of hereditary hypergraph families II", arXiv:2604.24412v1,
   https://arxiv.org/abs/2604.24412v1. Original paper copyright (c) 2026 Dömötör Pálvölgyi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24412.FiniteChecker

/-!
# Finite Witness Shard `2` of `8` for `h = 8` (`n = 23`)

This module verifies top-`3`-bit shard `2` (`highMask 20 S = 2097152`) for `PropertyK1`,
`PropertyK2`, and `(appendixFamily 8 3 470000).card` on `Fin 23`.

## Main declarations

- `Papers.arxiv_2604_24412.propertyK1_h8_shard2`
- `Papers.arxiv_2604_24412.propertyK2_h8_shard2`
- `Papers.arxiv_2604_24412.card_h8_shard2`

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex`, Appendix A
  (`\label{app:finite}`, Lemma `\ref{lem:small}`): `h = 8` exhaustive verification, shard `2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_24412

private theorem propertyK1_h8_shard2_l0 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 6 2097152 = true := by decide

private theorem propertyK1_h8_shard2_l1 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 2162688 = true := by decide

private theorem propertyK1_h8_shard2_l2 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 2228224 = true := by decide

private theorem propertyK1_h8_shard2_l3 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 2293760 = true := by decide

private theorem propertyK1_h8_shard2_l4 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 2359296 = true := by decide

private theorem propertyK1_h8_shard2_l5 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 2424832 = true := by decide

private theorem propertyK1_h8_shard2_l6 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 2490368 = true := by decide

private theorem propertyK1_h8_shard2_l7 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 2555904 = true := by decide

private theorem propertyK1_h8_shard2_l8 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 2621440 = true := by decide

private theorem propertyK1_h8_shard2_l9 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 2686976 = true := by decide

private theorem propertyK1_h8_shard2_l10 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 2752512 = true := by decide

private theorem propertyK1_h8_shard2_l11 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 2818048 = true := by decide

private theorem propertyK1_h8_shard2_l12 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 2883584 = true := by decide

private theorem propertyK1_h8_shard2_l13 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 2949120 = true := by decide

private theorem propertyK1_h8_shard2_l14 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 3014656 = true := by decide

private theorem propertyK1_h8_shard2_l15 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 3080192 = true := by decide

/-- Shard `2` of `PropertyK1` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK1_h8_shard2 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 20 6 2097152 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step propertyK1_h8_shard2_l0
    propertyK1_h8_shard2_l1) (recAll_step propertyK1_h8_shard2_l2 propertyK1_h8_shard2_l3))
    (recAll_step (recAll_step propertyK1_h8_shard2_l4 propertyK1_h8_shard2_l5) (recAll_step
    propertyK1_h8_shard2_l6 propertyK1_h8_shard2_l7))) (recAll_step (recAll_step (recAll_step
    propertyK1_h8_shard2_l8 propertyK1_h8_shard2_l9) (recAll_step propertyK1_h8_shard2_l10
    propertyK1_h8_shard2_l11)) (recAll_step (recAll_step propertyK1_h8_shard2_l12
    propertyK1_h8_shard2_l13) (recAll_step propertyK1_h8_shard2_l14 propertyK1_h8_shard2_l15))))

private theorem propertyK2_h8_shard2_l0 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 15 2097152 = true := by decide

private theorem propertyK2_h8_shard2_l1 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 2162688 = true := by decide

private theorem propertyK2_h8_shard2_l2 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 2228224 = true := by decide

private theorem propertyK2_h8_shard2_l3 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 2293760 = true := by decide

private theorem propertyK2_h8_shard2_l4 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 2359296 = true := by decide

private theorem propertyK2_h8_shard2_l5 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 2424832 = true := by decide

private theorem propertyK2_h8_shard2_l6 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 2490368 = true := by decide

private theorem propertyK2_h8_shard2_l7 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 12 2555904 = true := by decide

private theorem propertyK2_h8_shard2_l8 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 2621440 = true := by decide

private theorem propertyK2_h8_shard2_l9 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 2686976 = true := by decide

private theorem propertyK2_h8_shard2_l10 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 2752512 = true := by decide

private theorem propertyK2_h8_shard2_l11 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 12 2818048 = true := by decide

private theorem propertyK2_h8_shard2_l12 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 2883584 = true := by decide

private theorem propertyK2_h8_shard2_l13 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 12 2949120 = true := by decide

private theorem propertyK2_h8_shard2_l14 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 12 3014656 = true := by decide

private theorem propertyK2_h8_shard2_l15 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 11 3080192 = true := by decide

/-- Shard `2` of `PropertyK2` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK2_h8_shard2 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 20 15 2097152 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step propertyK2_h8_shard2_l0
    propertyK2_h8_shard2_l1) (recAll_step propertyK2_h8_shard2_l2 propertyK2_h8_shard2_l3))
    (recAll_step (recAll_step propertyK2_h8_shard2_l4 propertyK2_h8_shard2_l5) (recAll_step
    propertyK2_h8_shard2_l6 propertyK2_h8_shard2_l7))) (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard2_l8 propertyK2_h8_shard2_l9) (recAll_step propertyK2_h8_shard2_l10
    propertyK2_h8_shard2_l11)) (recAll_step (recAll_step propertyK2_h8_shard2_l12
    propertyK2_h8_shard2_l13) (recAll_step propertyK2_h8_shard2_l14 propertyK2_h8_shard2_l15))))

private theorem card_h8_shard2_l0 :
    recCount (appendixMaskMem 3 470000) 16 7 2097152 = 5389 := by decide

private theorem card_h8_shard2_l1 :
    recCount (appendixMaskMem 3 470000) 16 6 2162688 = 3712 := by decide

private theorem card_h8_shard2_l2 :
    recCount (appendixMaskMem 3 470000) 16 6 2228224 = 3767 := by decide

private theorem card_h8_shard2_l3 :
    recCount (appendixMaskMem 3 470000) 16 5 2293760 = 2039 := by decide

private theorem card_h8_shard2_l4 :
    recCount (appendixMaskMem 3 470000) 16 6 2359296 = 3705 := by decide

private theorem card_h8_shard2_l5 :
    recCount (appendixMaskMem 3 470000) 16 5 2424832 = 2068 := by decide

private theorem card_h8_shard2_l6 :
    recCount (appendixMaskMem 3 470000) 16 5 2490368 = 2051 := by decide

private theorem card_h8_shard2_l7 :
    recCount (appendixMaskMem 3 470000) 16 4 2555904 = 866 := by decide

private theorem card_h8_shard2_l8 :
    recCount (appendixMaskMem 3 470000) 16 6 2621440 = 3866 := by decide

private theorem card_h8_shard2_l9 :
    recCount (appendixMaskMem 3 470000) 16 5 2686976 = 2045 := by decide

private theorem card_h8_shard2_l10 :
    recCount (appendixMaskMem 3 470000) 16 5 2752512 = 2052 := by decide

private theorem card_h8_shard2_l11 :
    recCount (appendixMaskMem 3 470000) 16 4 2818048 = 856 := by decide

private theorem card_h8_shard2_l12 :
    recCount (appendixMaskMem 3 470000) 16 5 2883584 = 2033 := by decide

private theorem card_h8_shard2_l13 :
    recCount (appendixMaskMem 3 470000) 16 4 2949120 = 885 := by decide

private theorem card_h8_shard2_l14 :
    recCount (appendixMaskMem 3 470000) 16 4 3014656 = 836 := by decide

private theorem card_h8_shard2_l15 :
    recCount (appendixMaskMem 3 470000) 16 3 3080192 = 262 := by decide

/-- Shard `2` subset count (`36432`) for `appendixFamily 8 3 470000`. -/
theorem card_h8_shard2 :
    recCount (appendixMaskMem 3 470000) 20 7 2097152 = 36432 :=
  (recCount_step (recCount_step (recCount_step (recCount_step card_h8_shard2_l0 card_h8_shard2_l1
    rfl) (recCount_step card_h8_shard2_l2 card_h8_shard2_l3 rfl) rfl) (recCount_step
    (recCount_step card_h8_shard2_l4 card_h8_shard2_l5 rfl) (recCount_step card_h8_shard2_l6
    card_h8_shard2_l7 rfl) rfl) rfl) (recCount_step (recCount_step (recCount_step
    card_h8_shard2_l8 card_h8_shard2_l9 rfl) (recCount_step card_h8_shard2_l10 card_h8_shard2_l11
    rfl) rfl) (recCount_step (recCount_step card_h8_shard2_l12 card_h8_shard2_l13 rfl)
    (recCount_step card_h8_shard2_l14 card_h8_shard2_l15 rfl) rfl) rfl) rfl)

end Papers.arxiv_2604_24412

end
