/*
 * Copyright 2026 QGMoe
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2026 QGMoe
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.mc.command.node;

import com.google.common.collect.ImmutableList;
import moe.qingu.nickel.command.context.CommandContext;
import moe.qingu.nickel.command.context.ExecuteContext;
import moe.qingu.nickel.command.context.SuggestContext;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.node.StemNode;
import moe.qingu.nickel.mc.command.exception.NickelRawMCException;
import moe.qingu.nickel.mc.command.source.McCommandSource;
import moe.qingu.nickel.mc.command.source.McSuggestionBackground;
import moe.qingu.nickel.command.suggestor.Suggestion;
import moe.qingu.nickel.command.branch.CommandBranch;
import moe.qingu.nickel.neume.Neumes;
import moe.qingu.nickel.reader.InputReader;
import net.minecraft.command.CommandException;
import net.minecraft.command.ICommand;
import net.minecraft.command.ICommandSender;
import org.apache.commons.lang3.StringUtils;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import javax.annotation.OverridingMethodsMustInvokeSuper;
import java.util.List;

import static moe.qingu.nickel.mc.text.Nickel2MinecraftText.toMinecraft;

public abstract class MinecraftCommandNode<S extends McCommandSource> extends StemNode<S, McSuggestionBackground> implements ICommand {
    protected static final String EXAMPLE_USAGE = "example usage";

    protected final @Nonnull String name;
    protected final @Nonnull ImmutableList<String> aliases;
    protected @Nonnull String usage = EXAMPLE_USAGE;
    protected @Nullable CommandBranch branch;

    protected MinecraftCommandNode(final @Nonnull String name,
                                   final @Nonnull List<String> aliases,
                                   final @Nullable ICommandNode<? super S, ? super McSuggestionBackground> childNode) {
        super(childNode);
        this.name = name;
        this.aliases = ImmutableList.copyOf(aliases);
    }

    public final void setUsage(final @Nonnull String usage) {
        this.usage = usage;
    }

    @OverridingMethodsMustInvokeSuper
    public void init(){
        if(this.childNode == null) return;
        this.branch = this.childNode.branch();
        this.branch.concat(Neumes.literal(this.name));
        this.branch.finish();
    }

    @Nonnull
    @Override
    public final String getName() {
        return name;
    }

    @Nonnull
    @Override
    @SuppressWarnings("StringEquality")
    public final String getUsage(@Nonnull final ICommandSender sender) {
        if(usage == EXAMPLE_USAGE){
            if(branch == null) return StringUtils.EMPTY;
            return toMinecraft(branch.getDocument()).getFormattedText();
        }
        return usage;
    }

    @Nonnull
    @Override
    public final List<String> getAliases() {
        return aliases;
    }

    @Override
    public boolean isUsernameIndex(@Nonnull final String[] args,final int index) {
        return false;
    }

    @Override
    public final int compareTo(@Nonnull final ICommand o) {
        return getName().compareTo(o.getName());
    }

    protected final void execute(@Nonnull final ExecuteContext<? extends S> context) throws CommandException{
        if(this.childNode == null || this.branch == null) return;
        try (@Nonnull final CommandContext.ContextStack<?> ignored = context.enter(this.branch)){
            context.enter(this.childNode);
        }catch (final @Nonnull NickelRawMCException e){
            final Throwable t = e.getCause();
            if(t instanceof CommandException) throw (CommandException) t;
            else throw new RuntimeException(t);
        }catch (final @Nonnull NickelException e){
            e.printTo(context.source);
        }
    }

    @Override
    public final void execute(@Nonnull final InputReader<? extends S> input,
                              @Nonnull final ExecuteContext<? extends S> context) throws NickelException {
        if(this.childNode == null || this.branch == null) return;
        try (@Nonnull final CommandContext.ContextStack<?> ignored = context.enter(this.branch)){
            context.enter(this.childNode);
        }
    }

    @Nullable
    @Override
    public final Suggestion suggest(@Nonnull final InputReader<? extends S> input,
                              @Nonnull final SuggestContext<? extends S,? extends McSuggestionBackground> context)
            throws NickelException{
        if(this.childNode == null || this.branch == null) return null;
        try (@Nonnull final CommandContext.ContextStack<?> ignored = context.enter(this.branch)){
            return context.enter(this.childNode);
        }
    }

    @Override
    public final boolean isRouter() {
        return false;
    }
}
