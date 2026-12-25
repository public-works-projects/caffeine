from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from tempfile import TemporaryDirectory
import unittest

from review import FUNCTION, KERNEL, SOURCE, check, functions, measure


class ReviewTests(unittest.TestCase):
    def test_boundaries(self):
        for limits in (SOURCE, FUNCTION, KERNEL):
            with self.subTest(limits=limits):
                self.assertEqual(limits.classify(limits.review), "review")
                self.assertEqual(limits.classify(limits.maximum), "review")
                self.assertEqual(limits.classify(limits.maximum + 1), "error")
                self.assertEqual(limits.classify(limits.target - 1), "ok")
        self.assertEqual(SOURCE.classify(301), "above target")
        self.assertEqual(FUNCTION.classify(40), "ok")
        self.assertEqual(FUNCTION.classify(59), "above target")

    def test_file_lengths(self):
        for data, length in [(b"", 0), (b"a", 1), (b"a\r\n", 1), (b"a\n\n", 2)]:
            self.assertEqual(list(measure(Path("test.caf"), data)), [(SOURCE, 1, length)])
        for crate in ("steps", "trusted/limbs", "trusted/ordered"):
            path = Path("caffeine") / crate / "src/lib.rs"
            self.assertEqual(list(measure(path, b"")), [(KERNEL, 1, 0)])

    def test_binary_fonts_only(self):
        for filename, signature in [("a.otf", b"OTTO"), ("a.ttf", b"\0\1\0\0")]:
            with self.subTest(filename=filename):
                binary = signature + b"\0\n" * 700
                self.assertEqual(list(measure(Path(filename), binary)), [])
                self.assertEqual(list(measure(Path("LICENSE.txt"), binary)), [(SOURCE, 1, 700)])
                text = b"OTTO" + b"line\n" * 700
                self.assertEqual(list(measure(Path(filename), text)), [(SOURCE, 1, 700)])

    def test_function_spans(self):
        rust = b'''impl X {
    pub fn f(
        &self,
    ) {
        let _ = "}"; // }
        let _ = || {
            1
        };
    }
}
'''
        self.assertEqual(list(functions(Path("a.rs"), rust)), [(2, 8), (6, 3)])
        for path, data in [
            ("a.js", b"function f() {\n return 1;\n}"),
            ("a.js", b"function* g() {\n yield 1;\n}"),
            ("a.js", b"const h = function* () {\n yield 2;\n}"),
            ("a.js", b"class C { f() {\n return 1;\n} }"),
            ("a.js", b"const f = () => {\n return 1;\n}"),
            ("a.cpp", b'void f() {\n/* } */\n}\n'),
            ("a.h", b'class C { void f() {\n\n} };'),
            ("a.sh", b'f() {\n echo "}"\n}'),
            ("a.py", b'def f():\n    # comment\n    pass'),
            ("a.py", b'value = lambda: (\n    1\n)'),
            ("a.cpp", b'auto f = [] {\n    return 1;\n};'),
        ]:
            with self.subTest(path=path):
                self.assertEqual(list(functions(Path(path), data)), [(1, 3)])

    def test_bad_syntax_fails_closed(self):
        with self.assertRaises(ValueError):
            list(functions(Path("a.rs"), b"fn f() {"))

    def test_exit_status_at_the_limits(self):
        with TemporaryDirectory() as tmp, redirect_stdout(StringIO()):
            path = Path(tmp) / "example.rs"
            for size, expected in [(100, 0), (101, 1)]:
                path.write_bytes(b"fn f() {\n" + b"\n" * (size - 2) + b"}")
                self.assertEqual(check([path]), expected)
            for size, expected in [(600, 0), (601, 1)]:
                path.write_bytes(b"// line\n" * size)
                self.assertEqual(check([path]), expected)


if __name__ == "__main__":
    unittest.main()
