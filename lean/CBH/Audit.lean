import CBH.Statements

/-!
# Axiom audit

Each command prints the axioms a pinned declaration depends on. A declaration
whose proof tree still contains `sorry` lists `sorryAx`; a complete proof lists
only `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms CBH.mem_ringE_iff
#print axioms CBH.local_lemma
#print axioms CBH.principal_not_mem_ringE
#print axioms CBH.butson_step_one
#print axioms CBH.butson_step_two
#print axioms CBH.perfect_length_two
#print axioms CBH.perfect_length_four
#print axioms CBH.existsCirculantBH_iff
#print axioms CBH.openai_lemma_3_1
