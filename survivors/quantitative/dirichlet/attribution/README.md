# Analytic dependencies

[Module inventory](modules.json) lists SHA-256 hashes of the distributed Lean files with LF line endings. Paths are obtained by replacing the dots in the module name with slashes and appending the Lean extension inside the parent directory.

* [OpenAI](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/DirichletL) supplies 2,924 modules, ending at the nonvanishing theorem. See [license](OAI.LICENSE).
* [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0) supplies four modules by Alex Kontorovich and contributors, using [the OpenAI compatibility patch](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/patches/PrimeNumberTheoremAnd-lean4341.patch). See [license](PrimeNumberTheoremAnd.LICENSE).
* [RellichKondrachov](https://github.com/abenenson/rellich-kondrachov/tree/70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23) supplies 15 modules by Adam Benenson, using [the OpenAI compatibility patch](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/patches/rellich-kondrachov-lean4341.patch). The distribution adds a change notice to each adapted file. See [license](RellichKondrachov.LICENSE).

The repository includes the selected files with those changes applied. No patch application is needed to build it.
