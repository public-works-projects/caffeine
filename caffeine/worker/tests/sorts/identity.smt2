(declare-type-var A)
(declare-fun idf (A) A)
(assert (forall ((x A)) (= (idf x) x)))
(assert (not (= (idf 3) 3)))
