(declare-datatypes ((Lst 1)) ((par (T) ((nil) (cons (head T) (tail (Lst T)))))))
(declare-const xs (Lst Int))
(assert (= xs (cons 1 (as nil (Lst Int)))))
(assert (= (as nil (Lst Int)) xs))
