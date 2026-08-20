# Reports

These scripts print. They do not assert, they cannot fail, and their exit status
carries no information.

That is a legitimate thing for a script to be — a table regenerated for a reader
to compare against the paper is useful — but it must not be mistaken for a
check. The distinction is the point of this directory: anything here is
material, and anything in the directory above is a check that can fail.

Each file states the same thing in its own docstring, so that a reader who opens
one without seeing this file is not misled.
