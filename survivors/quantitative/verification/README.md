# Verification record

The [Windows audit](windows.txt) and [Linux audit](linux.txt) check six declarations in the Lean 4.34.1 development. The [Linux build](build.txt) completed 7,728 jobs. The Linux and Windows inputs matched by SHA-256.

Before publication we added a change notice to the 15 RellichKondrachov source files. A byte comparison after stripping those notices matched all 3,345 original Lean and build inputs. We then rechecked each of the 15 files, the top-level proof and the [six-declaration audit](release.txt) against the compiled dependencies on Linux. The [input manifest](inputs.sha256) uses the distributed bytes. Run the following in the parent directory on Linux.

~~~sh
sha256sum -c verification/inputs.sha256
~~~

The audit reports only propext, Classical.choice and Quot.sound. These are Lean checks. The separate direct argument has its own [independent kernel checks](../../direct/verification/README.md).
